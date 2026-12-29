//! Sinking of constructed objects (MIR-MEMORY.md §6).
//!
//! An inlined `new` allocates `this` (`new_this`), adds one field at a time
//! (`init_field`) and stamps the object (`publish_layout`). Where nothing
//! between the allocation and the stamp has an observable effect, the
//! object is made at the stamp instead, with all its fields
//! (`new_this.init`), and nothing before the stamp needs it.
//!
//! The blocks between the allocation and the stamp are the region. An edge
//! that leaves the region for a cold path (a failed guard)
//! goes to the allocation's `fail` edge, which exits before the `new`:
//! baseline then runs the whole `new`. That is sound because the region only
//! reads and allocates.

use std::collections::{BTreeMap, BTreeSet};

use crate::mir::entity::{Block, Inst, Value};
use crate::mir::func::{Edge, EdgeArg, Func, ValueDef};
use crate::mir::module::Module;
use crate::mir::opt::{replace_values, Cfg};
use crate::mir::ops::{effects, signature, ConstVal, Opcode, SuccRole, UnboxKind};
use crate::mir::types::{FieldSet, Type};

/// The most fields `new_this.init` makes: what its runtime helper's field set
/// holds.
const MAX_FIELDS: usize = FieldSet::WORD_BITS as usize;

/// The most allocations examined per function. Examining one scans the whole
/// function.
const MAX_TRIES: usize = 64;

/// Sink every `new_this` it can, innermost first (a constructor's own `new`s
/// come later in reverse postorder). Returns how many it sank.
pub fn sink_new(m: &Module, f: &mut Func) -> usize {
    let mut n = 0;
    let mut tried: BTreeSet<Inst> = BTreeSet::new();
    let mut cfg = Cfg::new(f);
    while tried.len() < MAX_TRIES {
        let Some((b, t)) = cfg
            .rpo
            .iter()
            .rev()
            .filter_map(|&b| f.terminator(b).map(|t| (b, t)))
            .find(|(_, t)| matches!(f.insts[*t].op, Opcode::NewThis(..) | Opcode::NewThisInit { .. }) && !tried.contains(t))
        else {
            break;
        };
        tried.insert(t);
        if let Some(p) = plan(m, f, &cfg, b, t) {
            tried.insert(apply(m, f, b, t, p));
            cfg = Cfg::new(f);
            f.layout.retain(|&b| cfg.reachable(b));
            f.loops.retain(|l| cfg.reachable(l.header));
            n += 1;
        }
    }
    n
}

/// What to do with an op that uses the object before its stamp.
enum Act {
    /// A conversion: gone with its result.
    Drop,
    /// A guard that the allocation proves, or an `init_field`: a jump to its
    /// `ok` successor, without the object.
    Pass,
    /// A frame slot the object is written to: `undefined` instead. An exit
    /// writes the frame's live slots, so nothing reads it.
    Undef(usize),
    /// A by-name read of a property the object does not have yet: a read of
    /// its prototype.
    FromProto,
}

struct Plan {
    new: Opcode,
    fields: Vec<Value>,
    aliases: BTreeSet<Value>,
    acts: Vec<(Block, Inst, Act)>,
    /// The edges that leave the region, to redirect to `fail`.
    leave: Vec<(Inst, usize)>,
    publish: Inst,
    publish_block: Block,
    /// Aliases used after the stamp.
    after: BTreeSet<Value>,
}

/// Whether the path starting at `b` leaves optimized code: a few blocks of
/// jumps and allocations ending in an exit.
fn is_cold(f: &Func, mut b: Block) -> bool {
    for _ in 0..4 {
        let Some(t) = f.terminator(b) else { return false };
        match f.insts[t].op {
            Opcode::Exit { .. } | Opcode::ExitThrow { .. } | Opcode::ExitInline { .. } | Opcode::Unreachable => {
                return true
            }
            Opcode::Jump | Opcode::ArgsObject | Opcode::RestArray(_) => b = f.insts[t].succs[0].block,
            _ => return false,
        }
    }
    false
}

/// Whether running `i` again from the start of the `new` cannot be observed.
fn restartable(m: &Module, f: &Func, region: &BTreeSet<Block>, i: Inst) -> bool {
    let d = &f.insts[i];
    match d.op {
        // Frame slots of this activation, which an exit rewrites.
        Opcode::FrameStore(_) | Opcode::InlineEnter => return true,
        // They advance an iterator, whose state no region describes.
        Opcode::IterStep | Opcode::TableNext(_) => return false,
        // The stamp of another object made in the region (`sink_new` works
        // innermost first), which only the region can reach.
        Opcode::PublishLayout => {
            return matches!(f.values[d.args[0]].def, ValueDef::Param(b, _)
                if region.iter().filter_map(|&p| f.terminator(p)).any(|t| {
                    matches!(f.insts[t].op, Opcode::NewThisInit { .. }) && f.insts[t].succs[0].block == b
                }))
        }
        _ => {}
    }
    let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
    let fx = effects(&d.op, &tys, m);
    fx.writes.is_empty() && !fx.may_run_js
}

#[allow(clippy::too_many_lines)]
fn plan(m: &Module, f: &Func, cfg: &Cfg, nb: Block, t: Inst) -> Option<Plan> {
    let d = &f.insts[t];
    // The fields it already has (`new_this.init`), and its layout.
    let (nslots, word, mut ctor, have) = match d.op {
        Opcode::NewThis(nslots, word) => (nslots, word, None, 0),
        Opcode::NewThisInit { nslots, word, key, types, n } => (nslots, word, Some((key, types)), n as usize),
        _ => return None,
    };
    let first = d.succs[0].block;
    let obj = match d.succs[0].args[..] {
        [EdgeArg::Out(0)] => f.blocks[first].params[0],
        _ => return None,
    };
    let mut preds: BTreeMap<Block, Vec<Block>> = BTreeMap::new();
    let mut uses: BTreeMap<Value, Vec<(Block, Inst, usize)>> = BTreeMap::new();
    let mut edge_uses: BTreeMap<Value, Vec<(Block, Inst)>> = BTreeMap::new();
    let mut pos: BTreeMap<Inst, (Block, usize)> = BTreeMap::new();
    for &b in &cfg.rpo {
        for (n, &i) in f.blocks[b].insts.iter().enumerate() {
            pos.insert(i, (b, n));
            for (k, &a) in f.insts[i].args.iter().enumerate() {
                uses.entry(a).or_default().push((b, i, k));
            }
            for e in &f.insts[i].succs {
                preds.entry(e.block).or_default().push(b);
                for a in &e.args {
                    if let EdgeArg::Value(v) = a {
                        edge_uses.entry(*v).or_default().push((b, i));
                    }
                }
            }
        }
    }
    let single_pred = |b: Block| preds.get(&b).is_some_and(|p| p.len() == 1);
    if !single_pred(first) {
        return None;
    }
    // The object's aliases, up to its stamp.
    let mut aliases = BTreeSet::from([obj]);
    let mut work = vec![obj];
    let mut publish: Option<Inst> = None;
    let mut inits: BTreeMap<crate::mir::entity::AtomId, (Inst, Value)> = BTreeMap::new();
    while let Some(u) = work.pop() {
        for &(_, i, k) in uses.get(&u).map(Vec::as_slice).unwrap_or(&[]) {
            let di = &f.insts[i];
            let v = match di.op {
                Opcode::Unbox(UnboxKind::Obj) | Opcode::Box | Opcode::Weaken => di.results[0],
                Opcode::GuardUnbox(UnboxKind::Obj) | Opcode::GuardCtor { .. } => {
                    if let Opcode::GuardCtor { key, types, .. } = di.op {
                        if ctor.is_some_and(|c| c != (key, types)) {
                            return None;
                        }
                        ctor = Some((key, types));
                    }
                    pass_output(f, &di.succs[0])?
                }
                Opcode::InitField(name) if k == 0 => {
                    if inits.insert(name, (i, di.args[1])).is_some_and(|(j, _)| j != i) {
                        return None;
                    }
                    pass_output(f, &di.succs[0])?
                }
                Opcode::PublishLayout => {
                    if publish.is_some_and(|p| p != i) {
                        return None;
                    }
                    publish = Some(i);
                    continue;
                }
                _ => continue,
            };
            if aliases.insert(v) {
                work.push(v);
            }
        }
    }
    let ((key, types), publish) = (ctor?, publish?);
    let (pb, pn) = pos[&publish];
    let fields = &m.layouts.get(&key)?.fields;
    if inits.is_empty() || fields.len() != have + inits.len() || fields.len() > MAX_FIELDS.min(nslots as usize) {
        return None;
    }
    // The region: what lies between the allocation and the stamp.
    let mut region = BTreeSet::from([pb]);
    let mut back = vec![pb];
    while let Some(b) = back.pop() {
        if b == first {
            continue;
        }
        if !cfg.dominates(first, b) || f.loops.iter().any(|l| l.header == b) || f.roots.iter().any(|r| r.block == b) {
            return None;
        }
        for &p in preds.get(&b).map(Vec::as_slice).unwrap_or(&[]) {
            // An exit in an inlined call that isn't the constructor's last
            // op comes back here. The edges to it leave through `fail`, so
            // nothing reaches it once the object is sunk.
            if f.terminator(p).is_some_and(|i| matches!(f.insts[i].op, Opcode::ExitInline { .. })) {
                continue;
            }
            if region.insert(p) {
                back.push(p);
            }
        }
    }
    if !region.contains(&first) {
        return None;
    }
    let before = |i: Inst| {
        let (b, n) = pos[&i];
        region.contains(&b) && (b != pb || n < pn)
    };
    let mut leave = vec![];
    for &b in &region {
        for &i in &f.blocks[b].insts {
            if !before(i) {
                break;
            }
            let on_obj = f.insts[i].args.first().is_some_and(|a| aliases.contains(a));
            if !(on_obj && matches!(f.insts[i].op, Opcode::InitField(_) | Opcode::GuardCtor { .. })) && !restartable(m, f, &region, i)
            {
                return None;
            }
            for (s, (role, e)) in f.succ_edges(i).enumerate() {
                if region.contains(&e.block) || role == SuccRole::Err {
                    continue;
                }
                if !is_cold(f, e.block) {
                    return None;
                }
                leave.push((i, s));
            }
        }
    }
    // Each field's value, which must be the same on every path. The
    // constructor must add the fields in the layout's order, as
    // `new_this.init` does: a program can observe the order.
    let mut vals = d.args[2..].to_vec();
    let mut last = (first, 0);
    for fd in &fields[have..] {
        let (i, v) = *inits.get(&fd.as_ref()?.name)?;
        let at = pos[&i];
        let in_order = if last.0 == at.0 { last.1 <= at.1 } else { cfg.dominates(last.0, at.0) };
        if !before(i) || !in_order || !cfg.dominates(at.0, pb) || aliases.contains(&v) {
            return None;
        }
        last = at;
        vals.push(v);
    }
    let new = Opcode::NewThisInit {
        nslots,
        word,
        key,
        types,
        n: u32::try_from(vals.len()).unwrap(),
    };
    let mut tys: Vec<Type> = d.args[..2].iter().map(|&v| f.values[v].ty).collect();
    tys.extend(vals.iter().map(|&v| f.values[v].ty));
    signature(&new, &tys, m).ok()?;
    // The blocks still reachable once the cold paths leave through `fail`,
    // and those of them reachable without passing the stamp.
    let left: BTreeSet<(Inst, usize)> = leave.iter().copied().collect();
    let reach = |stop: Option<Block>| {
        let mut seen: BTreeSet<Block> = f.roots.iter().map(|r| r.block).collect();
        let mut work: Vec<Block> = seen.iter().copied().collect();
        while let Some(b) = work.pop() {
            let Some(i) = f.terminator(b).filter(|_| stop != Some(b)) else { continue };
            for (s, e) in f.insts[i].succs.iter().enumerate() {
                if !left.contains(&(i, s)) && seen.insert(e.block) {
                    work.push(e.block);
                }
            }
        }
        seen
    };
    let (live, early) = (reach(None), reach(Some(pb)));
    let mut acts = vec![];
    let mut after = BTreeSet::new();
    let is_after = |b: Block, i: Inst| if b == pb { pos[&i].1 > pn } else { !early.contains(&b) };
    for &a in &aliases {
        for &(b, i, k) in uses.get(&a).map(Vec::as_slice).unwrap_or(&[]) {
            if !live.contains(&b) || i == publish {
                continue;
            }
            let di = &f.insts[i];
            if !before(i) {
                if !is_after(b, i) {
                    return None;
                }
                after.insert(a);
                continue;
            }
            let act = match di.op {
                Opcode::Unbox(_) | Opcode::Box | Opcode::Weaken => Act::Drop,
                Opcode::GuardUnbox(_) | Opcode::GuardCtor { .. } => Act::Pass,
                Opcode::InitField(_) if k == 0 => Act::Pass,
                // `this` only: the actuals can be read from the frame.
                Opcode::InlineEnter if k == 1 => Act::Undef(k),
                // Not a formal, which a mapped `arguments` object reads.
                Opcode::FrameStore(s) if s > f.frame_shape(f.inst_frame[i]).formals => Act::Undef(k),
                Opcode::GetPropData(name) if fields.iter().flatten().all(|fd| fd.name != name) => Act::FromProto,
                _ => return None,
            };
            if matches!(act, Act::Pass) && !single_pred(di.succs[0].block) {
                return None;
            }
            acts.push((b, i, act));
        }
        for &(b, i) in edge_uses.get(&a).map(Vec::as_slice).unwrap_or(&[]) {
            if live.contains(&b) {
                if !is_after(b, i) {
                    return None;
                }
                after.insert(a);
            }
        }
    }
    // A use after the stamp takes the published object, boxed or as an object
    // of no layout: one that still expects a state under construction has no
    // equivalent.
    if after.iter().any(|&a| f.values[a].ty.obj_info().is_some_and(|o| o.layout.is_some()) && !matches!(f.values[a].ty, Type::Val(_)))
    {
        return None;
    }
    if nb == pb || f.loops.iter().any(|l| l.entry.as_ref().is_some_and(|e| e.state.iter().any(|v| aliases.contains(v)))) {
        return None;
    }
    Some(Plan {
        new,
        fields: vals,
        aliases,
        acts,
        leave,
        publish,
        publish_block: pb,
        after,
    })
}

/// The param that takes output 0 of a guard over edge `e`, its block's only
/// param.
fn pass_output(f: &Func, e: &Edge) -> Option<Value> {
    match e.args[..] {
        [EdgeArg::Out(0)] => Some(f.blocks[e.block].params[0]),
        _ => None,
    }
}

/// Carry out `p`. Returns the new allocation.
fn apply(m: &Module, f: &mut Func, nb: Block, t: Inst, p: Plan) -> Inst {
    let d = f.insts[t].clone();
    let (fail, err) = (d.succs[1].clone(), d.succs[2].clone());
    for (i, s) in p.leave {
        f.insts[i].succs[s] = fail.clone();
    }
    // The allocation: a jump, or a check that the prototype is an object if
    // the region reads through it.
    let first = d.succs[0].block;
    f.blocks[first].params.clear();
    f.blocks[nb].insts.pop();
    let (op, args, succs) = if p.acts.iter().any(|(_, _, a)| matches!(a, Act::FromProto)) {
        let ok = Edge { block: first, args: vec![] };
        (Opcode::GuardUnbox(UnboxKind::Obj), vec![d.args[1]], vec![ok, fail.clone()])
    } else {
        (Opcode::Jump, vec![], vec![Edge { block: first, args: vec![] }])
    };
    let (j, _) = f.add_inst(nb, op, args, &[], succs);
    f.inst_frame[j] = f.inst_frame[t];
    f.inst_pc[j] = f.inst_pc[t];
    let undef = {
        let ty = crate::mir::ops::const_val_type(ConstVal::Undefined);
        let (c, r) = f.add_inst(first, Opcode::ConstVal(ConstVal::Undefined), vec![], &[ty], vec![]);
        f.inst_frame[c] = f.inst_frame[t];
        f.blocks[first].insts.pop();
        f.blocks[first].insts.insert(0, c);
        r[0]
    };
    for (b, i, act) in p.acts {
        match act {
            Act::Drop => f.blocks[b].insts.retain(|&x| x != i),
            Act::Pass => {
                let to = f.insts[i].succs[0].block;
                f.blocks[to].params.clear();
                f.insts[i].op = Opcode::Jump;
                f.insts[i].args.clear();
                f.insts[i].succs = vec![Edge { block: to, args: vec![] }];
            }
            Act::Undef(k) => f.insts[i].args[k] = undef,
            Act::FromProto => {
                let Opcode::GetPropData(name) = f.insts[i].op else { unreachable!() };
                f.insts[i].op = Opcode::GetBaseData(name);
                f.insts[i].args[0] = d.args[1];
            }
        }
    }
    // The object, made at its stamp.
    let pb = p.publish_block;
    let at = f.blocks[pb].insts.iter().position(|&i| i == p.publish).unwrap();
    let rest = f.blocks[pb].insts.split_off(at);
    let next = f.add_block();
    let mut args = d.args[..2].to_vec();
    args.extend(&p.fields);
    let tys: Vec<Type> = args.iter().map(|&v| f.values[v].ty).collect();
    let made_ty = signature(&p.new, &tys, m).expect("checked by `plan`").outputs[0];
    let made = f.add_param(next, made_ty);
    let ok = Edge {
        block: next,
        args: vec![EdgeArg::Out(0)],
    };
    let (n, _) = f.add_inst(pb, p.new, args, &[], vec![ok, fail, err]);
    f.inst_frame[n] = f.inst_frame[p.publish];
    f.inst_pc[n] = f.inst_pc[p.publish];
    f.insts[p.publish].args[0] = made;
    f.blocks[next].insts = vec![p.publish];
    // Its later uses, of the published object.
    let obj = f.insts[p.publish].results[0];
    let mut subst = BTreeMap::new();
    for a in p.after {
        let ty = f.values[a].ty;
        let mut v = obj;
        if matches!(ty, Type::Val(_)) {
            let bt = crate::mir::ops::box_type(&f.values[v].ty).expect("objects box");
            v = conv(f, next, p.publish, Opcode::Box, v, bt);
        }
        subst.insert(a, conv(f, next, p.publish, Opcode::Weaken, v, ty));
    }
    f.blocks[next].insts.extend(rest.into_iter().skip(1));
    for l in &mut f.loops {
        if l.preheader == pb {
            l.preheader = next;
        }
    }
    replace_values(f, &subst);
    for a in p.aliases {
        f.values[a].def = ValueDef::Unused;
    }
    n
}

/// `op v` of type `ty`, appended to `b` in `like`'s frame.
fn conv(f: &mut Func, b: Block, like: Inst, op: Opcode, v: Value, ty: Type) -> Value {
    let (i, r) = f.add_inst(b, op, vec![v], &[ty], vec![]);
    f.inst_frame[i] = f.inst_frame[like];
    f.inst_pc[i] = f.inst_pc[like];
    r[0]
}
