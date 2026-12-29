//! The MIR validator.
//!
//! Every invariant an optimization relies on is structural (MIR.md §0),
//! and this is where the structure is checked. There is no flow typing:
//! a value's type is the one it was defined with, and the checks below
//! are what make that type true wherever the value is used. The eight
//! families, in the order they run:
//!
//! 1. **Structure**: one terminator per block, at the end; successors
//!    exist and match the op's shape; edge arity; roots; every natural
//!    loop declared. (Reducibility is not required: §5.4.)
//! 2. **Dominance**, over every root at once (a virtual super-root).
//! 3. **Edge subtyping**: args and outputs within the param's type.
//! 4. **Operand types**: the op's rule accepts its operands, and declared
//!    result types are supertypes of the rule's.
//! 5. **Fences**: nothing of a killed type is live across a fence, except
//!    through a weaker-typed param on a fence edge.
//! 6. **Predicted or dynamic**: every static kill is covered by the op's
//!    prediction witness; kills on `ok_dirty` edges are exempt.
//! 7. **Raw across GC**: no `Raw` value is live across a may-GC op.
//! 8. **Boundary**: exits and onramp roots carry exactly the frame, all
//!    `Val(⊤)`; every declared loop has a unique preheader.
//!
//! A structural failure stops the run (later checks assume a well-formed
//! CFG); the other families all run and report every error they find.

use std::collections::{BTreeMap, BTreeSet};

use crate::ids::LayoutKey;
use crate::mir::entity::{AtomId, Block, EntityMap, Inst, Value};
use crate::mir::func::{EdgeArg, Func, RootKind, ValueDef};
use crate::mir::module::Module;
use crate::mir::ops::{effects, signature, Effects, KillSite, Opcode, Sig, SuccRole};
use crate::mir::print::{kill_str, mnemonic, type_str_in};
use crate::mir::types::{is_subtype, KeyRange, LayoutState, ObjInfo, ObjKind, Type};

/// Which family of check an error comes from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Check {
    Structure,
    Dominance,
    EdgeType,
    OperandType,
    Fence,
    Prediction,
    RawGc,
    Boundary,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VerifyError {
    pub check: Check,
    pub block: Option<Block>,
    pub msg: String,
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.block {
            Some(b) => write!(f, "{:?} in {b}: {}", self.check, self.msg),
            None => write!(f, "{:?}: {}", self.check, self.msg),
        }
    }
}

struct Verifier<'a> {
    m: &'a Module,
    f: &'a Func,
    errors: Vec<VerifyError>,
    /// The block each instruction sits in (layout blocks only).
    inst_block: EntityMap<Inst, Option<Block>>,
    preds: BTreeMap<Block, Vec<Block>>,
    /// Reverse postorder from the virtual root; unreachable blocks absent.
    rpo: Vec<Block>,
    rpo_index: BTreeMap<Block, usize>,
    /// Immediate dominators; roots map to `None` (the virtual root).
    idom: BTreeMap<Block, Option<Block>>,
    /// Pre/post numbers of each block in the dominator tree, for O(1)
    /// dominance queries.
    dom_num: BTreeMap<Block, (u32, u32)>,
    /// Where each instruction sits: its block and position.
    inst_pos: BTreeMap<Inst, (Block, usize)>,
    sigs: EntityMap<Inst, Option<Sig>>,
    live_in: BTreeMap<Block, BTreeSet<Value>>,
    /// `live_in` for the fence checks: uses in throw blocks do not count
    /// (`is_throw_block`: nothing in one relies on a killable component),
    /// wherever the throw block is, behind an `exit.inline`'s `err` edge
    /// too.
    live_in_fence: BTreeMap<Block, BTreeSet<Value>>,
    /// The blocks for which `is_throw_block` holds.
    throw_blocks: BTreeSet<Block>,
}

impl<'a> Verifier<'a> {
    fn err(&mut self, check: Check, block: Option<Block>, msg: String) {
        self.errors.push(VerifyError { check, block, msg });
    }

    fn ty(&self, v: Value) -> Type {
        self.f.values[v].ty
    }

    fn ts(&self, t: &Type) -> String {
        type_str_in(Some(self.m), t)
    }

    fn vt(&self, v: Value) -> String {
        format!("{v} ({})", self.ts(&self.ty(v)))
    }

    // --- 1. structure ---------------------------------------------------

    fn structure(&mut self) {
        let f = self.f;
        let in_layout: BTreeSet<Block> = f.layout.iter().copied().collect();
        if in_layout.len() != f.layout.len() {
            self.err(
                Check::Structure,
                None,
                "a block appears twice in the layout".into(),
            );
        }
        let n_entry = f.roots.iter().filter(|r| r.kind == RootKind::Entry).count();
        if n_entry != 1 {
            self.err(
                Check::Structure,
                None,
                format!("expected one entry root, found {n_entry}"),
            );
        }
        let mut seen_roots = BTreeSet::new();
        for r in &f.roots {
            if !in_layout.contains(&r.block) {
                self.err(
                    Check::Structure,
                    None,
                    format!("root {} is not in the layout", r.block),
                );
            }
            if !seen_roots.insert(r.block) {
                self.err(
                    Check::Structure,
                    None,
                    format!("{} is a root twice", r.block),
                );
            }
        }
        for &b in &f.layout {
            let insts = &f.blocks[b].insts;
            if insts.is_empty() {
                self.err(Check::Structure, Some(b), "block has no terminator".into());
                continue;
            }
            for (i, &inst) in insts.iter().enumerate() {
                if let Some(prev) = self.inst_block[inst] {
                    self.err(
                        Check::Structure,
                        Some(b),
                        format!("{inst} also appears in {prev}"),
                    );
                }
                self.inst_block[inst] = Some(b);
                let d = &f.insts[inst];
                let last = i + 1 == insts.len();
                if d.op.is_terminator() && !last {
                    self.err(
                        Check::Structure,
                        Some(b),
                        format!("terminator {} is not the last instruction", mnemonic(&d.op)),
                    );
                }
                if last && !d.op.is_terminator() {
                    self.err(Check::Structure, Some(b), "block has no terminator".into());
                }
                let roles = d.op.roles();
                if d.succs.len() != roles.len() {
                    self.err(
                        Check::Structure,
                        Some(b),
                        format!(
                            "{} has {} successor(s), expected {}",
                            mnemonic(&d.op),
                            d.succs.len(),
                            roles.len()
                        ),
                    );
                    continue;
                }
                for (role, e) in roles.iter().zip(&d.succs) {
                    if !in_layout.contains(&e.block) {
                        self.err(
                            Check::Structure,
                            Some(b),
                            format!(
                                "{} targets {}, which is not in the function",
                                role.name(),
                                e.block
                            ),
                        );
                        continue;
                    }
                    let np = f.blocks[e.block].params.len();
                    if e.args.len() != np {
                        self.err(
                            Check::Structure,
                            Some(b),
                            format!(
                                "edge {} to {} passes {} arg(s), but it has {np} param(s)",
                                role.name(),
                                e.block,
                                e.args.len()
                            ),
                        );
                    }
                    if !role.carries_outputs()
                        && e.args.iter().any(|a| matches!(a, EdgeArg::Out(_)))
                    {
                        self.err(
                            Check::Structure,
                            Some(b),
                            format!(
                                "the {} edge cannot carry outputs of {}",
                                role.name(),
                                mnemonic(&d.op)
                            ),
                        );
                    }
                }
                for (k, &v) in d.results.iter().enumerate() {
                    if f.values[v].def != ValueDef::Result(inst, k as u32) {
                        self.err(
                            Check::Structure,
                            Some(b),
                            format!("{v}'s definition does not name {inst}"),
                        );
                    }
                }
            }
            for (k, &v) in f.blocks[b].params.iter().enumerate() {
                if f.values[v].def != ValueDef::Param(b, k as u32) {
                    self.err(
                        Check::Structure,
                        Some(b),
                        format!("{v}'s definition does not name {b}"),
                    );
                }
            }
        }
    }

    // --- 2. CFG, dominance, loops ------------------------------------------

    fn cfg(&mut self) {
        let f = self.f;
        for &b in &f.layout {
            self.preds.entry(b).or_default();
        }
        for &b in &f.layout {
            for s in f.succs(b) {
                self.preds.entry(s).or_default().push(b);
            }
        }
        for r in &f.roots {
            if !self.preds[&r.block].is_empty() {
                self.err(
                    Check::Structure,
                    Some(r.block),
                    "a root has predecessors".to_string(),
                );
            }
        }
        // Postorder DFS from the virtual root: roots in order.
        let mut visited = BTreeSet::new();
        let mut post = vec![];
        for r in &f.roots {
            if visited.contains(&r.block) {
                continue;
            }
            visited.insert(r.block);
            let mut stack = vec![(r.block, f.succs(r.block), 0usize)];
            while let Some((b, succs, i)) = stack.last_mut() {
                if *i < succs.len() {
                    let s = succs[*i];
                    *i += 1;
                    if visited.insert(s) {
                        let ss = f.succs(s);
                        stack.push((s, ss, 0));
                    }
                } else {
                    post.push(*b);
                    stack.pop();
                }
            }
        }
        post.reverse();
        self.rpo = post;
        self.rpo_index = self.rpo.iter().enumerate().map(|(i, &b)| (b, i)).collect();
        // Cooper-Harvey-Kennedy over the virtual root.
        let roots: BTreeSet<Block> = f.roots.iter().map(|r| r.block).collect();
        let mut idom: BTreeMap<Block, Option<Option<Block>>> = BTreeMap::new();
        for &r in &roots {
            idom.insert(r, Some(None));
        }
        let rpo_index = &self.rpo_index;
        // Walk up the idom chain; `None` is the virtual root.
        let intersect =
            |idom: &BTreeMap<Block, Option<Option<Block>>>, a: Option<Block>, b: Option<Block>| {
                let (mut a, mut b) = (a, b);
                while a != b {
                    match (a, b) {
                        (None, _) | (_, None) => return None,
                        (Some(x), Some(y)) => {
                            if rpo_index[&x] > rpo_index[&y] {
                                a = idom[&x].unwrap();
                            } else {
                                b = idom[&y].unwrap();
                            }
                        }
                    }
                }
                a
            };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &self.rpo {
                if roots.contains(&b) {
                    continue;
                }
                let mut new: Option<Option<Block>> = None;
                for &p in &self.preds[&b] {
                    if idom.get(&p).is_some_and(|d| d.is_some()) {
                        new = Some(match new {
                            None => Some(p),
                            Some(cur) => intersect(&idom, cur, Some(p)),
                        });
                    }
                }
                if idom.get(&b) != Some(&new) {
                    idom.insert(b, new);
                    changed = true;
                }
            }
        }
        self.idom = idom
            .into_iter()
            .filter_map(|(b, d)| d.map(|d| (b, d)))
            .collect();
        // Number the dominator tree (children of the virtual root are the
        // roots) so that `a` dominates `b` iff `b`'s interval nests in
        // `a`'s.
        let mut children: BTreeMap<Option<Block>, Vec<Block>> = BTreeMap::new();
        for (&b, &d) in &self.idom {
            children.entry(d).or_default().push(b);
        }
        let mut n = 0u32;
        let mut stack: Vec<(Block, bool)> = children
            .get(&None)
            .map(|c| c.iter().rev().map(|&b| (b, false)).collect())
            .unwrap_or_default();
        let mut pre: BTreeMap<Block, u32> = BTreeMap::new();
        while let Some((b, done)) = stack.pop() {
            if done {
                self.dom_num.insert(b, (pre[&b], n));
                n += 1;
                continue;
            }
            pre.insert(b, n);
            n += 1;
            stack.push((b, true));
            if let Some(c) = children.get(&Some(b)) {
                stack.extend(c.iter().rev().map(|&c| (c, false)));
            }
        }
        for (b, bd) in f.blocks.iter() {
            if self.reachable(b) {
                for (i, &inst) in bd.insts.iter().enumerate() {
                    self.inst_pos.insert(inst, (b, i));
                }
            }
        }
    }

    fn dominates(&self, a: Block, b: Block) -> bool {
        match (self.dom_num.get(&a), self.dom_num.get(&b)) {
            (Some(&(apre, apost)), Some(&(bpre, bpost))) => apre <= bpre && bpost <= apost,
            _ => false,
        }
    }

    fn reachable(&self, b: Block) -> bool {
        self.rpo_index.contains_key(&b)
    }

    /// Where a value is defined: its block and position (-1 for params).
    fn def_point(&self, v: Value) -> Option<(Block, isize)> {
        match self.f.values.get(v)?.def {
            ValueDef::Param(b, _) => Some((b, -1)),
            ValueDef::Result(inst, _) => match self.inst_pos.get(&inst) {
                Some(&(b, pos)) => Some((b, pos as isize)),
                None => {
                    let b = self.inst_block[inst]?;
                    let pos = self.f.blocks[b].insts.iter().position(|&i| i == inst)?;
                    Some((b, pos as isize))
                }
            },
            ValueDef::Unused => None,
        }
    }

    fn dominance(&mut self) {
        let f = self.f;
        for &b in &self.rpo.clone() {
            for (pos, &inst) in f.blocks[b].insts.iter().enumerate() {
                let d = &f.insts[inst];
                let edge_vals = d.succs.iter().flat_map(|e| {
                    e.args.iter().filter_map(|a| match a {
                        EdgeArg::Value(v) => Some(*v),
                        EdgeArg::Out(_) => None,
                    })
                });
                for v in d.args.iter().copied().chain(edge_vals) {
                    match self.def_point(v) {
                        None => self.err(
                            Check::Dominance,
                            Some(b),
                            format!("{v} is used but not defined"),
                        ),
                        Some((db, dpos)) => {
                            let ok = self.reachable(db)
                                && self.dominates(db, b)
                                && (db != b || dpos < pos as isize);
                            if !ok {
                                self.err(
                                    Check::Dominance,
                                    Some(b),
                                    format!("use of {v} in {} is not dominated by its definition in {db}", mnemonic(&d.op)),
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Loops are declared, not inferred (§5.2), and the CFG need not be
    /// reducible (§5.4). Each declared loop's preheader jumps only to its
    /// header and is its only predecessor from outside the loop body; and
    /// every natural loop (an edge to a dominating block) is declared, so
    /// LICM never meets an undeclared one.
    fn loops(&mut self) {
        let f = self.f;
        let mut declared: BTreeMap<Block, Block> = BTreeMap::new();
        for l in &f.loops {
            if declared.insert(l.header, l.preheader).is_some() {
                self.err(
                    Check::Structure,
                    Some(l.header),
                    format!("loop header {} is declared twice", l.header),
                );
            }
        }
        for &b in &self.rpo.clone() {
            for s in f.succs(b) {
                if self.dominates(s, b) && !declared.contains_key(&s) {
                    self.err(
                        Check::Structure,
                        Some(b),
                        format!(
                            "edge {b} -> {s} closes a loop, but {s} is not a declared loop header"
                        ),
                    );
                }
            }
        }
        // What a generator's resume reaches: the rest of a loop iteration
        // from a yield's landing, re-entering its loop at the header past
        // the preheader. (`licm` sees the preheader does not dominate the
        // loop then, and leaves it alone.)
        let mut resumed: BTreeSet<Block> = BTreeSet::new();
        let mut work: Vec<Block> = f
            .roots
            .iter()
            .filter(|r| matches!(r.kind, RootKind::Resume { .. }))
            .map(|r| r.block)
            .collect();
        while let Some(b) = work.pop() {
            if resumed.insert(b) {
                work.extend(f.succs(b));
            }
        }
        for (h, p) in declared {
            if !self.reachable(h) {
                continue;
            }
            let body = self.loop_body(h, p);
            if f.succs(p) != vec![h] {
                self.err(
                    Check::Boundary,
                    Some(h),
                    format!("loop preheader {p} must jump only to its header {h}"),
                );
            }
            // A predecessor other than `p` that `h` cannot reach enters the
            // loop from outside. (One that `h` can reach is a latch, even
            // when an onramp side-enters the loop elsewhere.)
            let outside: Vec<String> = self.preds[&h]
                .iter()
                .filter(|&&q| q != p && self.reachable(q) && !body.contains(&q) && !resumed.contains(&q))
                .map(|q| q.to_string())
                .collect::<BTreeSet<_>>()
                .into_iter()
                .collect();
            if !outside.is_empty() {
                self.err(
                    Check::Boundary,
                    Some(h),
                    format!(
                        "loop header {h} is entered from outside the loop by [{}], not only by its preheader {p}",
                        outside.join(", ")
                    ),
                );
            }
        }
    }

    /// The body of the loop headed by `h` with preheader `p`: its latches
    /// (predecessors of `h` other than `p` that `h` reaches) and every block
    /// that reaches a latch without passing through `h`, plus `h` itself.
    pub(crate) fn loop_body(&self, h: Block, p: Block) -> BTreeSet<Block> {
        let f = self.f;
        let mut fwd = BTreeSet::new();
        let mut work = f.succs(h);
        while let Some(b) = work.pop() {
            if fwd.insert(b) {
                work.extend(f.succs(b));
            }
        }
        let mut body = BTreeSet::from([h]);
        let mut work: Vec<Block> = self.preds[&h]
            .iter()
            .copied()
            .filter(|&q| q != p && fwd.contains(&q))
            .collect();
        while let Some(b) = work.pop() {
            if body.insert(b) {
                work.extend(self.preds[&b].iter().copied());
            }
        }
        body
    }

    // --- 3, 4. types ------------------------------------------------------

    fn types(&mut self) {
        let f = self.f;
        for &b in &self.rpo.clone() {
            for &inst in &f.blocks[b].insts {
                let d = &f.insts[inst];
                let arg_tys: Vec<Type> = d.args.iter().map(|&v| self.ty(v)).collect();
                let sig = match signature(&d.op, &arg_tys, self.m) {
                    Ok(s) => s,
                    Err(e) => {
                        self.err(
                            Check::OperandType,
                            Some(b),
                            format!("{}: {e}", mnemonic(&d.op)),
                        );
                        continue;
                    }
                };
                if sig.results.len() != d.results.len() {
                    self.err(
                        Check::OperandType,
                        Some(b),
                        format!(
                            "{} defines {} result(s), expected {}",
                            mnemonic(&d.op),
                            d.results.len(),
                            sig.results.len()
                        ),
                    );
                } else {
                    for (&v, rule) in d.results.iter().zip(&sig.results) {
                        if !is_subtype(rule, &self.ty(v)) {
                            self.err(
                                Check::OperandType,
                                Some(b),
                                format!(
                                    "{}: result {} is not a supertype of the rule's {}",
                                    mnemonic(&d.op),
                                    self.vt(v),
                                    self.ts(rule)
                                ),
                            );
                        }
                    }
                }
                for (role, e) in f.succ_edges(inst) {
                    let params = &f.blocks[e.block].params;
                    for (a, &p) in e.args.iter().zip(params) {
                        let (what, t) = match *a {
                            EdgeArg::Value(v) => (v.to_string(), self.ty(v)),
                            EdgeArg::Out(k) => match sig.outputs.get(k as usize) {
                                Some(t) => (format!("output %{k}"), *t),
                                None => {
                                    self.err(
                                        Check::EdgeType,
                                        Some(b),
                                        format!("{} has no output %{k}", mnemonic(&d.op)),
                                    );
                                    continue;
                                }
                            },
                        };
                        if !is_subtype(&t, &self.ty(p)) {
                            let why = if t.repr() != self.ty(p).repr() {
                                " (different representations)"
                            } else {
                                ""
                            };
                            self.err(
                                Check::EdgeType,
                                Some(b),
                                format!(
                                    "{} edge to {}: {what} ({}) is not a subtype of param {}{why}",
                                    role.name(),
                                    e.block,
                                    self.ts(&t),
                                    self.vt(p)
                                ),
                            );
                        }
                    }
                }
                self.sigs[inst] = Some(sig);
            }
        }
    }

    // --- liveness -----------------------------------------------------------

    fn edge_uses(&self, inst: Inst) -> Vec<Value> {
        self.f.insts[inst]
            .succs
            .iter()
            .flat_map(|e| e.args.iter())
            .filter_map(|a| match a {
                EdgeArg::Value(v) => Some(*v),
                EdgeArg::Out(_) => None,
            })
            .collect()
    }

    /// Standard backward liveness. Edge args are uses at the terminator;
    /// params are defined at their block's entry. Ghosts count.
    fn liveness(&mut self) {
        let f = self.f;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in self.rpo.iter().rev() {
                let mut live = self.live_out(b);
                for &inst in f.blocks[b].insts.iter().rev() {
                    self.step_back(inst, &mut live);
                }
                for p in &f.blocks[b].params {
                    live.remove(p);
                }
                if self.live_in.get(&b) != Some(&live) {
                    self.live_in.insert(b, live);
                    changed = true;
                }
            }
        }
    }

    fn live_out(&self, b: Block) -> BTreeSet<Value> {
        let mut out = BTreeSet::new();
        for s in self.f.succs(b) {
            if let Some(l) = self.live_in.get(&s) {
                out.extend(l.iter().copied());
            }
        }
        out
    }

    /// `live_in_fence`, by the same dataflow as `liveness` with every throw
    /// block's live-in empty.
    fn fence_liveness(&mut self) {
        let f = self.f;
        self.throw_blocks = self.rpo.iter().copied().filter(|&b| self.is_throw_block(b)).collect();
        let mut changed = true;
        while changed {
            changed = false;
            for &b in self.rpo.iter().rev() {
                if self.throw_blocks.contains(&b) {
                    continue;
                }
                let mut live = self.live_out_fence(b);
                for &inst in f.blocks[b].insts.iter().rev() {
                    self.step_back(inst, &mut live);
                }
                for p in &f.blocks[b].params {
                    live.remove(p);
                }
                if self.live_in_fence.get(&b) != Some(&live) {
                    self.live_in_fence.insert(b, live);
                    changed = true;
                }
            }
        }
    }

    fn live_out_fence(&self, b: Block) -> BTreeSet<Value> {
        let mut out = BTreeSet::new();
        for s in self.f.succs(b) {
            if let Some(l) = self.live_in_fence.get(&s) {
                out.extend(l.iter().copied());
            }
        }
        out
    }

    /// Move `live` from after `inst` to before it.
    fn step_back(&self, inst: Inst, live: &mut BTreeSet<Value>) {
        let d = &self.f.insts[inst];
        for r in &d.results {
            live.remove(r);
        }
        live.extend(d.args.iter().copied());
        live.extend(self.edge_uses(inst));
    }

    // --- 5, 6, 7. fences, predictions, GC -------------------------------------

    /// A shared throw block: no params with a killable component, and only
    /// upcasts, constants, the global and frame stores on the way to
    /// `exit.throw` (or, spliced into a caller, `exit.inline.throw`). It may first make the objects that baseline's
    /// frame has and this one doesn't, each allocation continuing in another
    /// block: the arguments object or rest array, and literals that `sroa` or `pea` left
    /// out. A `lit.init` or guard must be of a literal made on the way, whose layout
    /// the throwing op can't have changed. Nothing here relies on a killable
    /// component, so an `err` edge into such a block need not weaken
    /// (§5.3).
    fn is_throw_block(&self, b: Block) -> bool {
        let f = self.f;
        if f.blocks[b].params.iter().any(|&p| !self.ty(p).killable_components().is_empty()) {
            return false;
        }
        let mut fresh: BTreeSet<Value> = BTreeSet::new();
        let mut seen = BTreeSet::from([b]);
        let mut work = vec![b];
        while let Some(b) = work.pop() {
            let Some((&last, rest)) = f.blocks[b].insts.split_last() else {
                return false;
            };
            let only_boxes = rest.iter().all(|&i| match f.insts[i].op {
                Opcode::Unbox(_) => {
                    let made = fresh.contains(&f.insts[i].args[0]);
                    fresh.extend(f.insts[i].results.iter().filter(|_| made));
                    made
                }
                Opcode::Box
                | Opcode::BoxDouble
                | Opcode::Weaken
                | Opcode::FrameStore(_)
                | Opcode::ConstVal(_)
                | Opcode::ConstI32(_)
                | Opcode::ConstF64(_)
                | Opcode::ConstBool(_)
                | Opcode::ConstObj(_)
                | Opcode::ConstStr(_)
                | Opcode::GlobalObject
                | Opcode::GlobalLexicalEnv
                | Opcode::PrivateKey(_) => true,
                Opcode::StampFresh(_) => fresh.contains(&f.insts[i].args[0]),
                _ => false,
            });
            let d = &f.insts[last];
            let allowed = match d.op {
                Opcode::ExitThrow { .. } | Opcode::ExitInline { throw: true, .. } => true,
                Opcode::ArgsObject | Opcode::RestArray(_) | Opcode::LitNew(_) | Opcode::Jump => true,
                Opcode::LitInit(..) | Opcode::GuardUnbox(_) | Opcode::GuardKind(_) | Opcode::GuardLayout { .. } => {
                    fresh.contains(&d.args[0])
                }
                Opcode::Unreachable => true,
                _ => false,
            };
            if !only_boxes || !allowed {
                return false;
            }
            if matches!(d.op, Opcode::ExitThrow { .. } | Opcode::ExitInline { .. }) {
                continue;
            }
            for e in &d.succs {
                // Guards pass on the object they were given.
                let object = matches!(
                    d.op,
                    Opcode::LitNew(_) | Opcode::GuardUnbox(_) | Opcode::GuardKind(_) | Opcode::GuardLayout { .. }
                );
                if object && self.preds[&e.block].len() == 1 {
                    let made = e.args.iter().zip(&f.blocks[e.block].params);
                    fresh.extend(made.filter(|(a, _)| matches!(a, EdgeArg::Out(0))).map(|(_, &p)| p));
                }
                if seen.insert(e.block) {
                    work.push(e.block);
                }
            }
        }
        true
    }

    fn fences(&mut self) {
        let f = self.f;
        self.fence_liveness();
        for &b in &self.rpo.clone() {
            // Walk both: the full live set for the GC check, the fence set
            // (throw blocks' uses left out) for the kill checks.
            let mut live = self.live_out(b);
            let mut flive = self.live_out_fence(b);
            // Walk backward so `live` is the set live after each inst.
            for &inst in f.blocks[b].insts.iter().rev() {
                let d = &f.insts[inst];
                let arg_tys: Vec<Type> = d.args.iter().map(|&v| self.ty(v)).collect();
                let fx = effects(&d.op, &arg_tys, self.m);
                let site = d.op.kill_site(&fx);
                self.stale_views(b, inst, &flive);
                if site == KillSite::None && !fx.may_gc {
                    // Neither a fence nor a GC point: nothing to check
                    // (and no need to build the live set's copy).
                    self.step_back(inst, &mut live);
                    self.step_back(inst, &mut flive);
                    continue;
                }
                let name = mnemonic(&d.op);
                let across: Vec<Value> = live
                    .iter()
                    .copied()
                    .filter(|v| !d.results.contains(v))
                    .collect();
                let fence_across: Vec<Value> = flive
                    .iter()
                    .copied()
                    .filter(|v| !d.results.contains(v))
                    .collect();
                if site == KillSite::Op {
                    for &v in &fence_across {
                        if fx.kill.matches(&self.ty(v)) {
                            let msg = format!(
                                "{} is live across {name}, which kills {{{}}}",
                                self.vt(v),
                                kill_str(&fx.kill)
                            );
                            self.err(Check::Fence, Some(b), msg);
                        }
                    }
                }
                if matches!(site, KillSite::OkEdge | KillSite::DirtyEdge) {
                    self.fence_edges(b, inst, &fx);
                }
                if matches!(site, KillSite::Op | KillSite::OkEdge) {
                    let covered = f.witness(inst).is_some_and(|w| w.may_kill.covers(&fx.kill));
                    if !covered {
                        let have = f.witness(inst).map_or("no witness".to_string(), |w| {
                            format!("!pred{{{}}}", kill_str(&w.may_kill))
                        });
                        self.err(
                            Check::Prediction,
                            Some(b),
                            format!(
                                "{name} statically kills {{{}}}, which its prediction does not cover ({have})",
                                kill_str(&fx.kill)
                            ),
                        );
                    }
                }
                if fx.may_gc {
                    self.raw_across_gc(b, inst, &fx, &across);
                }
                self.step_back(inst, &mut live);
                self.step_back(inst, &mut flive);
            }
        }
    }

    /// Ops that change the class word of an object they are given without
    /// killing a claim: no value live after one may still claim what the word
    /// was. For a `restamp`, see `Module::restamp_ends`. An op that adds a field
    /// or stamps an object ends the state that its operand's other copies are
    /// typed with.
    fn stale_views(&mut self, b: Block, inst: Inst, live: &BTreeSet<Value>) {
        let f = self.f;
        let d = &f.insts[inst];
        let claim = |v: Value| self.ty(v).obj_info().and_then(|o| o.layout);
        let constructing = |v: Value| {
            claim(v).filter(|c| matches!(c.state, LayoutState::Constructing(_))).map(|c| c.keys)
        };
        let stale: Vec<Value> = match d.op {
            Opcode::Restamp(r) => live.iter().copied().filter(|&v| self.m.restamp_ends(r, &self.ty(v))).collect(),
            // They only stamp an object that has every field.
            Opcode::CtorStamp(k, n, _) | Opcode::CtorPublish(k, n, _) => {
                let k = KeyRange::one(LayoutKey::new(k));
                let complete = |v: Value| {
                    claim(v).and_then(|c| c.state.fields()).is_some_and(|s| s.0.count_ones() >= n)
                };
                live.iter().copied().filter(|&v| constructing(v) == Some(k) && complete(v)).collect()
            }
            Opcode::InitField(_) | Opcode::PublishLayout => {
                let o = self.object(d.args[0]);
                // If the add fails, the object is as it was.
                let after: BTreeSet<Value> = match d.succs.first() {
                    Some(ok) => {
                        let passed = ok.args.iter().filter_map(|a| match a {
                            EdgeArg::Value(v) => Some(*v),
                            EdgeArg::Out(_) => None,
                        });
                        self.live_in_fence.get(&ok.block).into_iter().flatten().copied().chain(passed).collect()
                    }
                    None => live.clone(),
                };
                after.into_iter().filter(|&v| constructing(v).is_some() && self.object(v) == o).collect()
            }
            _ => return,
        };
        let name = mnemonic(&d.op);
        for v in stale.into_iter().filter(|v| !d.results.contains(v)) {
            let msg = format!("{} is live after {name}, which changes the class word it claims", self.vt(v));
            self.err(Check::Fence, Some(b), msg);
        }
    }

    /// The value that `v` is a conversion of.
    fn object(&self, mut v: Value) -> Value {
        while let Some(ValueDef::Result(i, 0)) = self.f.values.get(v).map(|d| d.def) {
            if !matches!(self.f.insts[i].op, Opcode::Box | Opcode::Unbox(_) | Opcode::Weaken) {
                break;
            }
            v = self.f.insts[i].args[0];
        }
        v
    }

    fn fence_edges(&mut self, b: Block, inst: Inst, fx: &Effects) {
        let f = self.f;
        let name = mnemonic(&f.insts[inst].op);
        for (role, e) in f.succ_edges(inst) {
            let kill = f.insts[inst].op.kill_on(fx, role);
            if kill.is_empty() || (role == SuccRole::Err && self.throw_blocks.contains(&e.block)) {
                continue;
            }
            let live_in = self.live_in_fence.get(&e.block).cloned().unwrap_or_default();
            for v in live_in {
                if kill.matches(&self.ty(v)) {
                    let msg = format!(
                        "{} is live into {} across the {} edge of {name}, which kills {{{}}}",
                        self.vt(v),
                        e.block,
                        role.name(),
                        kill_str(&kill)
                    );
                    self.err(Check::Fence, Some(b), msg);
                }
            }
            for (a, &p) in e.args.iter().zip(&f.blocks[e.block].params) {
                if let EdgeArg::Value(v) = a {
                    if kill.matches(&self.ty(p)) {
                        let msg = format!(
                            "{v} flows across the {} edge of {name} into param {}, which keeps a component it kills ({{{}}}); weaken the param",
                            role.name(),
                            self.vt(p),
                            kill_str(&kill)
                        );
                        self.err(Check::Fence, Some(b), msg);
                    }
                }
            }
        }
    }

    fn raw_across_gc(&mut self, b: Block, inst: Inst, _fx: &Effects, across: &[Value]) {
        let f = self.f;
        let name = mnemonic(&f.insts[inst].op);
        let is_raw = |v: &Value| matches!(f.values[*v].ty, Type::Raw(_));
        let mut bad: BTreeSet<Value> = BTreeSet::new();
        if !f.insts[inst].op.is_terminator() {
            bad.extend(across.iter().copied().filter(is_raw));
        } else {
            for e in &f.insts[inst].succs {
                if let Some(l) = self.live_in.get(&e.block) {
                    bad.extend(l.iter().copied().filter(is_raw));
                }
                for a in &e.args {
                    if let EdgeArg::Value(v) = a {
                        if is_raw(v) {
                            bad.insert(*v);
                        }
                    }
                }
            }
        }
        for v in bad {
            let msg = format!("raw pointer {} is live across may-GC {name}", self.vt(v));
            self.err(Check::RawGc, Some(b), msg);
        }
    }

    /// The lowering joins all `exit.inline`s of a frame in one block before they
    /// go on. A raw value isn't in a rooting slot, so it has to dominate that block:
    /// one made in the exit's own block can't be passed on the exit's edges.
    fn inline_exits(&mut self) {
        let f = self.f;
        for &b in &self.rpo.clone() {
            let Some(t) = f.terminator(b).filter(|&t| matches!(f.insts[t].op, Opcode::ExitInline { .. })) else {
                continue;
            };
            for v in self.edge_uses(t) {
                let own = matches!(f.values[v].def, ValueDef::Result(i, _) if self.inst_block[i] == Some(b));
                if own && !self.ty(v).repr().is_managed() {
                    let msg = format!("{} is made in the block of an exit.inline and passed on its edge", self.vt(v));
                    self.err(Check::Boundary, Some(b), msg);
                }
            }
        }
    }

    /// A GC scans the current frame and those it is inlined into. So no other
    /// inline frame may be read by a later op, unless it is entered first.
    fn inline_frames(&mut self) {
        let f = self.f;
        if f.inline_frames.is_empty() {
            return;
        }
        let gcs = |i: Inst| {
            let op = &f.insts[i].op;
            matches!(op, Opcode::InitField(_) | Opcode::StoreElem(true))
                || op.roles().iter().any(|r| matches!(r, SuccRole::Err | SuccRole::OkDirty))
        };
        let encloses = |outer: u32, mut fr: u32| {
            while fr != 0 && fr != outer {
                fr = f.inline_frames[fr as usize - 1].parent;
            }
            fr == outer
        };
        let transfer = |b: Block, live_in: &BTreeMap<Block, BTreeSet<u32>>, errors: Option<&mut Vec<VerifyError>>| {
            let mut live: BTreeSet<u32> = f.succs(b).iter().filter_map(|s| live_in.get(s)).flatten().copied().collect();
            let mut found = vec![];
            for &i in f.blocks[b].insts.iter().rev() {
                let fr = f.inst_frame[i];
                if f.insts[i].op == Opcode::InlineEnter {
                    live.remove(&fr);
                    continue;
                }
                if !gcs(i) {
                    continue;
                }
                if let Some(l) = live.iter().find(|&&l| !encloses(l, fr)) {
                    let msg = format!("{} may GC in frame {fr}, while frame {l} is in use", mnemonic(&f.insts[i].op));
                    found.push(VerifyError { check: Check::Boundary, block: Some(b), msg });
                }
                if fr != 0 {
                    live.insert(fr);
                }
            }
            if let Some(e) = errors {
                e.extend(found);
            }
            live
        };
        let mut live_in: BTreeMap<Block, BTreeSet<u32>> = BTreeMap::new();
        loop {
            let mut changed = false;
            for &b in self.rpo.iter().rev() {
                let live = transfer(b, &live_in, None);
                changed |= live_in.insert(b, live.clone()).is_none_or(|old| old != live);
            }
            if !changed {
                break;
            }
        }
        for &b in &self.rpo {
            transfer(b, &live_in, Some(&mut self.errors));
        }
        for r in &f.roots {
            if let Some(l) = live_in.get(&r.block).and_then(|l| l.first()) {
                let msg = format!("frame {l} is in use at a root");
                self.errors.push(VerifyError { check: Check::Boundary, block: Some(r.block), msg });
            }
        }
    }

    /// A private name stands for a symbol that the runtime may not have yet, and
    /// another evaluation of the class has other symbols. An op that uses the name
    /// as a key needs a `check.private` of its scope on every path to it. Nothing
    /// ends that fact. (`load_slot` and `private.has` depend on a layout, not on a
    /// key.)
    fn private_names(&mut self) {
        let (m, f) = (self.m, self.f);
        if m.privates.is_empty() {
            return;
        }
        let checked = private_checks(f, &self.rpo);
        for &b in &self.rpo.clone() {
            for &i in &f.blocks[b].insts {
                let op = &f.insts[i].op;
                if matches!(op, Opcode::LoadSlot(_) | Opcode::PrivateHas(..)) {
                    continue;
                }
                // `new_this.init` adds the first fields of its layout.
                let made = match op {
                    Opcode::NewThisInit { key, n, .. } => m
                        .layouts
                        .get(key)
                        .map(|l| l.fields.iter().take(*n as usize).flatten().map(|f| f.name).collect())
                        .unwrap_or_default(),
                    _ => vec![],
                };
                for a in crate::mir::ops::op_atoms(op).into_iter().chain(made) {
                    let Some(p) = m.privates.get(&a) else { continue };
                    if !checked.get(&b).is_some_and(|c| c.contains(&p.leader)) {
                        self.err(
                            Check::OperandType,
                            Some(b),
                            format!("{} names a private name that isn't checked", mnemonic(op)),
                        );
                    }
                }
            }
        }
    }

    // --- 8. boundary ------------------------------------------------------------

    fn boundary(&mut self) {
        let f = self.f;
        for &b in &self.rpo.clone() {
            for &inst in &f.blocks[b].insts {
                let d = &f.insts[inst];
                let Some((pc, nargs, nlocals)) = d.op.frame_operands() else {
                    continue;
                };
                let name = mnemonic(&d.op);
                let frame = f.frame_shape(f.inst_frame[inst]);
                if nargs != frame.formals || nlocals != frame.locals {
                    self.err(
                        Check::Boundary,
                        Some(b),
                        format!(
                            "{name} pc={pc} carries {nargs} arg(s) and {nlocals} local(s); the frame has {} and {}",
                            frame.formals, frame.locals
                        ),
                    );
                }
                match frame.exit_arity(pc) {
                    None => self.err(
                        Check::Boundary,
                        Some(b),
                        format!("{name}: no stack depth is recorded for pc {pc}"),
                    ),
                    Some(n) if n != d.args.len() => {
                        let depth = frame.depths[&pc];
                        self.err(
                            Check::Boundary,
                            Some(b),
                            format!(
                                "{name} pc={pc} carries {} operand(s); the frame needs {n} (stack depth {depth})",
                                d.args.len()
                            ),
                        );
                    }
                    Some(_) => {}
                }
                // Any representation the lowering can box: it boxes each
                // operand at the exit hub for the frame's shape (§5.1).
                for &v in &d.args {
                    let t = self.ty(v);
                    if !matches!(t, Type::Val(_)) && crate::mir::ops::box_type(&t).is_err() {
                        self.err(
                            Check::Boundary,
                            Some(b),
                            format!("{name} operand {} cannot be boxed", self.vt(v)),
                        );
                    }
                }
            }
        }
        for r in &f.roots {
            let params = &f.blocks[r.block].params;
            match r.kind {
                RootKind::Entry => {
                    let want = 2 + f.frame.formals as usize;
                    if params.len() != want {
                        self.err(
                            Check::Boundary,
                            Some(r.block),
                            format!("entry root takes {} param(s); expected callee, this and {} formal(s)", params.len(), f.frame.formals),
                        );
                        continue;
                    }
                    // The callee is this script's function, whatever else is known.
                    let callee = Type::Obj(ObjInfo::kind(ObjKind::Function(Some(f.script))));
                    let t0 = self.ty(params[0]);
                    if !(t0.is_val_top() || is_subtype(&callee, &t0)) {
                        self.err(
                            Check::Boundary,
                            Some(r.block),
                            format!(
                                "entry callee param {} claims more than the callee's identity",
                                self.vt(params[0])
                            ),
                        );
                    }
                    for &p in &params[1..] {
                        if !self.ty(p).is_val_top() {
                            self.err(
                                Check::Boundary,
                                Some(r.block),
                                format!("entry param {} must be val (⊤)", self.vt(p)),
                            );
                        }
                    }
                }
                RootKind::Onramp(pc) | RootKind::Resume { pc, .. } => {
                    match f.frame.exit_arity(pc) {
                        None => self.err(
                            Check::Boundary,
                            Some(r.block),
                            format!("onramp root: no stack depth is recorded for pc {pc}"),
                        ),
                        Some(n) if n != params.len() => self.err(
                            Check::Boundary,
                            Some(r.block),
                            format!(
                                "onramp root at pc {pc} takes {} param(s); the frame needs {n}",
                                params.len()
                            ),
                        ),
                        Some(_) => {}
                    }
                    for &p in params {
                        if !self.ty(p).is_val_top() {
                            self.err(
                                Check::Boundary,
                                Some(r.block),
                                format!("onramp param {} must be val (⊤)", self.vt(p)),
                            );
                        }
                    }
                }
            }
        }
    }
}

/// The scopes of private names, by their first names, that `check.private` has
/// passed for on every path to each block of `rpo`.
pub(crate) fn private_checks(f: &Func, rpo: &[Block]) -> BTreeMap<Block, BTreeSet<AtomId>> {
    let mut checked: BTreeMap<Block, BTreeSet<AtomId>> = BTreeMap::new();
    for r in &f.roots {
        checked.insert(r.block, BTreeSet::new());
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in rpo {
            let (Some(have), Some(t)) = (checked.get(&b).cloned(), f.terminator(b)) else { continue };
            for (role, e) in f.succ_edges(t) {
                let mut out = have.clone();
                if let (Opcode::CheckPrivate(a, _), SuccRole::Ok) = (f.insts[t].op, role) {
                    out.insert(a);
                }
                let new = match checked.get(&e.block) {
                    None => out,
                    Some(old) => old.intersection(&out).copied().collect(),
                };
                if checked.get(&e.block) != Some(&new) {
                    checked.insert(e.block, new);
                    changed = true;
                }
            }
        }
    }
    checked
}

/// Check `f` (a function of `m`). Returns every error found.
pub fn verify(m: &Module, f: &Func) -> Result<(), Vec<VerifyError>> {
    let mut v = Verifier {
        m,
        f,
        errors: vec![],
        inst_block: EntityMap::new(),
        preds: BTreeMap::new(),
        rpo: vec![],
        rpo_index: BTreeMap::new(),
        idom: BTreeMap::new(),
        dom_num: BTreeMap::new(),
        inst_pos: BTreeMap::new(),
        sigs: EntityMap::new(),
        live_in: BTreeMap::new(),
        live_in_fence: BTreeMap::new(),
        throw_blocks: BTreeSet::new(),
    };
    v.structure();
    if v.errors.is_empty() {
        v.cfg();
    }
    if v.errors.is_empty() {
        v.loops();
        v.dominance();
        v.types();
        v.liveness();
        v.fences();
        v.inline_exits();
        v.inline_frames();
        v.private_names();
        v.boundary();
    }
    if v.errors.is_empty() {
        Ok(())
    } else {
        Err(v.errors)
    }
}

/// Check every function of `m`.
pub fn verify_module(m: &Module) -> Result<(), Vec<VerifyError>> {
    let errors: Vec<VerifyError> = m
        .funcs
        .iter()
        .filter_map(|f| verify(m, f).err())
        .flatten()
        .collect();
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}
