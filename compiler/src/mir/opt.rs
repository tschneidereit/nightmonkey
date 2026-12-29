//! MIR optimization passes (MIR.md §10).
//!
//! - [`fold_guards`]: guard folding (§10.1), by type and by availability.
//! - [`forward_params`]: a param of a block with one predecessor is the
//!   value that predecessor passes.
//! - [`crate::mir::mem::mem_vn`]: heap reads numbered by the memory
//!   version they read, and store-to-load forwarding (MIR-MEMORY.md §3).
//! - [`licm`]: loop-invariant code motion of pure ops and of reads no
//!   op in the loop may write, into the loop's preheader.
//! - [`canon_loads`]: a `load_field` whose receiver proves its slot is a
//!   `load_slot`, a pure read (MIR-MEMORY.md §1.1).
//! - [`optimize`]: all, to a fixpoint.

use std::collections::{BTreeMap, BTreeSet, HashMap};

use crate::mir::entity::{Block, EntityRef, Inst, Value};
use crate::mir::func::{Edge, EdgeArg, Func, RootKind, ValueDef};
use crate::mir::module::Module;
use crate::mir::ops::{
    arith_range, effects, may_neg_zero, signature, ArithOp, ConstVal, Effects, KillSite, Opcode, SuccRole, UnboxKind,
};
use crate::mir::types::{is_subtype, IRange, KillPattern, LayoutState, Type};

/// A guard's identity: its op (with its static params) and its operand.
type GuardKey = (Opcode, Value);

/// Whether edge `k` of terminator `t` is a fence that kills a component
/// of `v`'s type.
fn fence_kills(m: &Module, f: &Func, t: Inst, k: usize, v: Value) -> bool {
    let d = &f.insts[t];
    let tys: Vec<Type> = d.args.iter().map(|&a| f.values[a].ty).collect();
    let fx = effects(&d.op, &tys, m);
    let kill = match d.op.kill_site(&fx) {
        KillSite::Op => fx.kill,
        _ => d.op.roles().get(k).map_or(KillPattern::NONE, |&r| d.op.kill_on(&fx, r)),
    };
    kill.matches(&f.values[v].ty)
}

/// A guard's operand up to unboxing: `unbox` is a pure function of its
/// operand, so guards on two unboxings of one value are the same guard. A
/// ToInt32 is another number than its operand.
pub(super) fn canon(f: &Func, v: Value) -> Value {
    match f.values[v].def {
        ValueDef::Result(i, 0) if matches!(f.insts[i].op, Opcode::Unbox(k) if k.keeps_value()) => f.insts[i].args[0],
        _ => v,
    }
}

pub(super) fn is_guard(op: &Opcode) -> bool {
    matches!(
        op,
        Opcode::GuardUnbox(_)
            | Opcode::GuardTags(_)
            | Opcode::GuardKind(_)
            | Opcode::GuardLayout { .. }
            | Opcode::GuardSingleton(_)
            | Opcode::GuardScript(_)
            | Opcode::MethodLoad { .. }
            | Opcode::CheckFuse(_)
            | Opcode::CheckBinding(..)
            | Opcode::CheckPrivate(..)
            | Opcode::IntToI32
            | Opcode::GuardRange(_)
            | Opcode::F64ToIntExact
    )
}

/// Whether an available check `a` proves `b` where their facts' types
/// agree: a binding's checks differ in what they prove of it, not in
/// their fact (a read's fact is a write's).
fn check_implies(a: &Opcode, b: &Opcode) -> bool {
    match (a, b) {
        (Opcode::CheckBinding(x, ka), Opcode::CheckBinding(y, kb)) => x == y && ka.implies(*kb),
        // The type names the function's script only, which two methods can share.
        (Opcode::MethodLoad { .. }, _) => a == b,
        // The number may be another one than its ToInt32.
        (Opcode::GuardUnbox(UnboxKind::ToInt32), _) => a == b,
        _ => true,
    }
}

/// The operand a guard is keyed by: its operand up to unboxing, or, for
/// an operand-less check (`check.fuse`), a stand-in. A layout guard is keyed
/// by its operand up to boxing and weakening too, which keep the object.
fn guard_arg(f: &Func, d: &crate::mir::func::InstData) -> Value {
    let Some(&a) = d.args.first() else { return Value::from_u32(u32::MAX) };
    if !matches!(d.op, Opcode::GuardLayout { .. }) {
        return canon(f, a);
    }
    let mut v = a;
    while let ValueDef::Result(i, 0) = f.values[v].def {
        if !matches!(f.insts[i].op, Opcode::Unbox(_) | Opcode::Box | Opcode::Weaken) {
            break;
        }
        v = f.insts[i].args[0];
    }
    v
}

/// The params of `b` whose type claims a layout, as `fold_guards`' facts: a
/// layout guard of the same object folds into the param while no fence has
/// killed the claim. The facts are keyed by an op that isn't a guard, so that
/// a guard of the object doesn't replace them.
fn proven_params(f: &Func, b: Block) -> impl Iterator<Item = (GuardKey, Value)> + '_ {
    f.blocks[b].params.iter().filter_map(|&p| {
        let Type::Obj(info) = f.values[p].ty else { return None };
        info.layout.filter(|c| c.state == LayoutState::Published)?;
        Some(((PROVEN, p), p))
    })
}

const PROVEN: Opcode = Opcode::Weaken;

/// Predecessors, reverse postorder from the roots, and immediate
/// dominators (over a virtual root above every root).
pub(crate) struct Cfg {
    pub(crate) rpo: Vec<Block>,
    /// Pre/post numbers in the dominator tree, by block index; `None` for
    /// an unreachable block.
    dom: Vec<Option<(u32, u32)>>,
}

impl Cfg {
    pub(crate) fn new(f: &Func) -> Cfg {
        let n = f.blocks.len();
        let succs: Vec<Vec<Block>> = {
            let mut v = vec![vec![]; n];
            for &b in &f.layout {
                v[b.index()] = f.succs(b);
            }
            v
        };
        let mut preds: Vec<Vec<Block>> = vec![vec![]; n];
        for &b in &f.layout {
            for &s in &succs[b.index()] {
                preds[s.index()].push(b);
            }
        }
        let mut seen = vec![false; n];
        let mut rpo = vec![];
        for r in &f.roots {
            if std::mem::replace(&mut seen[r.block.index()], true) {
                continue;
            }
            let mut stack = vec![(r.block, 0usize)];
            while let Some((b, i)) = stack.last_mut() {
                if let Some(&s) = succs[b.index()].get(*i) {
                    *i += 1;
                    if !std::mem::replace(&mut seen[s.index()], true) {
                        stack.push((s, 0));
                    }
                } else {
                    rpo.push(*b);
                    stack.pop();
                }
            }
        }
        rpo.reverse();
        let mut order = vec![0usize; n];
        for (i, &b) in rpo.iter().enumerate() {
            order[b.index()] = i;
        }
        // Cooper-Harvey-Kennedy. The outer `None` is a block not reached
        // yet, the inner one the virtual root.
        let mut idom: Vec<Option<Option<Block>>> = vec![None; n];
        let mut is_root = vec![false; n];
        for r in &f.roots {
            idom[r.block.index()] = Some(None);
            is_root[r.block.index()] = true;
        }
        let intersect = |idom: &[Option<Option<Block>>], a: Block, b: Block| {
            let (mut a, mut b) = (Some(a), Some(b));
            while a != b {
                match (a, b) {
                    (Some(x), Some(y)) => {
                        if order[x.index()] > order[y.index()] {
                            a = idom[x.index()].unwrap();
                        } else {
                            b = idom[y.index()].unwrap();
                        }
                    }
                    _ => return None,
                }
            }
            a
        };
        let mut changed = true;
        while changed {
            changed = false;
            for &b in &rpo {
                if is_root[b.index()] {
                    continue;
                }
                let mut new: Option<Option<Block>> = None;
                for &p in &preds[b.index()] {
                    if idom[p.index()].is_none() {
                        continue;
                    }
                    new = Some(match new {
                        None => Some(p),
                        Some(None) => None,
                        Some(Some(cur)) => intersect(&idom, cur, p),
                    });
                }
                if new.is_some() && idom[b.index()] != new {
                    idom[b.index()] = new;
                    changed = true;
                }
            }
        }
        // The dominator tree's children, in block order.
        let mut top = vec![];
        let mut children: Vec<Vec<Block>> = vec![vec![]; n];
        let mut by_index = rpo.clone();
        by_index.sort_unstable();
        for &b in &by_index {
            match idom[b.index()].unwrap() {
                None => top.push(b),
                Some(d) => children[d.index()].push(b),
            }
        }
        let mut dom = vec![None; n];
        let mut num = 0u32;
        let mut pre = vec![0u32; n];
        let mut stack: Vec<(Block, bool)> = top.iter().rev().map(|&b| (b, false)).collect();
        while let Some((b, done)) = stack.pop() {
            if done {
                dom[b.index()] = Some((pre[b.index()], num));
                num += 1;
                continue;
            }
            pre[b.index()] = num;
            num += 1;
            stack.push((b, true));
            stack.extend(children[b.index()].iter().rev().map(|&c| (c, false)));
        }
        Cfg { rpo, dom }
    }

    /// Whether `b` is reachable from a root.
    pub(crate) fn reachable(&self, b: Block) -> bool {
        self.dom.get(b.index()).is_some_and(Option::is_some)
    }

    pub(crate) fn dominates(&self, a: Block, b: Block) -> bool {
        match (self.dom.get(a.index()), self.dom.get(b.index())) {
            (Some(&Some((ap, aq))), Some(&Some((bp, bq)))) => ap <= bp && bq <= aq,
            _ => false,
        }
    }
}

/// Where a value is defined: its block.
pub(crate) fn def_block(f: &Func, v: Value, inst_block: &BTreeMap<Inst, Block>) -> Option<Block> {
    match f.values[v].def {
        ValueDef::Param(b, _) => Some(b),
        ValueDef::Result(i, _) => inst_block.get(&i).copied(),
        ValueDef::Unused => None,
    }
}

/// The value a guard's `ok` edge hands its successor as output 0: the
/// param receiving it.
pub(crate) fn ok_output(f: &Func, ok: &Edge) -> Option<Value> {
    let k = ok.args.iter().position(|a| *a == EdgeArg::Out(0))?;
    Some(f.blocks[ok.block].params[k])
}

/// Whether `trunc_demand` runs.
const TRUNC_DEMAND: bool = true;

/// The largest magnitude that a truncation-demanded value may have: past
/// 2^53 a double sum or product rounds before ToInt32 sees it, and the
/// wrapped int32 result would no longer be its ToInt32.
const TRUNC_MAG_CAP: u64 = 1 << 53;

/// Truncation demand over SSA (§10.6: rewrite `.ovf` to `.wrap` under
/// ToInt32 demand). An int32 add, sub or mul whose result only ever reaches
/// ToInt32 -- a bit op or shift operand (a shift count is masked to five
/// bits, so it too sees only low bits), another such op, or a
/// block param whose own uses are all of these -- cannot have its
/// overflow (or a product's -0) observed: ToInt32 of the exact double result
/// is the wrapping int32 result. Such an `i32.add.ovf` becomes
/// `i32.add.wrap` and a jump, and its overflow exit goes away.
///
/// Unlike the builder's `int32_demand`, which follows the operand stack
/// within one block, this follows values through locals and block
/// params, so `h += h << 10; h ^= h >> 6` (a hash mix, where the sum
/// passes through the local) wraps too.
///
/// Exact only while the double result is: each value has a bound on its
/// spec magnitude (an int32's comes from its range, a sum's is the sum of its
/// operands', a product's the product, a param's the max over its incoming
/// values), and a chain past `TRUNC_MAG_CAP` -- any add carried around a loop,
/// a product of two unknown int32s -- keeps its check. So does one whose checked
/// result has a range that something may rely on (`range_is_free`).
///
/// Returns how many ops it rewrote.
pub fn trunc_demand(m: &Module, f: &mut Func) -> usize {
    // Each rewrite drops an overflow exit, and an exit holds the sums live
    // at it: another round may find them demanded.
    let mut total = 0;
    loop {
        let n = trunc_demand_once(m, f);
        if n == 0 {
            // The builder wraps some arithmetic itself (`int32_demand`).
            if RECOVER_AT_EXITS {
                recover_at_exits(m, f);
            }
            return total;
        }
        total += n;
    }
}

/// Whether no use of int32 arithmetic `i` can have been folded because of its
/// check. The result has the same range without the check: any int32, or one that
/// can't overflow.
///
/// Otherwise the check has to stay. A sum of two non-negative int32s that passed
/// its check is not negative, for example, and the builder and the optimizer may
/// have folded a use because of that. A product that passed its check is not -0
/// either. `r - 0` and `r * 0` fold to 0 because of that, but only if the range
/// of `r` has no negative values.
fn range_is_free(f: &Func, i: Inst) -> bool {
    let d = &f.insts[i];
    match d.op {
        Opcode::I32Wrap(_) => f.values[d.results[0]].ty == Type::I32_TOP,
        Opcode::I32Ovf(op) => match (f.values[d.args[0]].ty, f.values[d.args[1]].ty) {
            (Type::I32(x), Type::I32(y)) => {
                let (lo, hi) = arith_range(op, x, y);
                let (min, max) = (IRange::I32.lo.into(), IRange::I32.hi.into());
                let fits = lo >= min && hi <= max && !(lo >= 0 && may_neg_zero(op, x, y));
                let any = lo <= min && hi >= max;
                fits || (any && ok_output(f, &d.succs[0]).map_or(true, |r| f.values[r].ty == Type::I32_TOP))
            }
            _ => false,
        },
        _ => false,
    }
}

fn trunc_demand_once(m: &Module, f: &mut Func) -> usize {
    use crate::mir::func::InstData;
    // Reachable blocks only: a rewritten check's exit block stays in the
    // layout, unreached, with the values it would have written.
    let live = Cfg::new(f).rpo;
    let is_int = |f: &Func, v: Value| matches!(f.values[v].ty, Type::I32(_));
    let arith = |op: &Opcode| {
        matches!(
            op,
            Opcode::I32Ovf(ArithOp::Add | ArithOp::Sub | ArithOp::Mul)
                | Opcode::I32Wrap(ArithOp::Add | ArithOp::Sub | ArithOp::Mul)
        )
    };
    // The value such an op produces: a wrap's result, an ovf's `ok`
    // output param (`None` when the ok edge drops it).
    let produced = |f: &Func, d: &InstData| -> Option<Value> {
        match d.op {
            Opcode::I32Wrap(_) => d.results.first().copied(),
            Opcode::I32Ovf(_) => ok_output(f, &d.succs[0]),
            _ => None,
        }
    };
    #[derive(Clone, Copy)]
    enum Use {
        Arg(Inst),
        Param(Value),
        Full,
        // An exit's operand: it needs the exact value, which an exit can
        // recompute from a sum's operands (`recover_at_exits`).
        Exit,
    }
    let mut uses: HashMap<Value, Vec<Use>> = HashMap::new();
    for &b in &live {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            let is_exit = RECOVER_AT_EXITS && matches!(d.op, Opcode::Exit { .. });
            for &a in &d.args {
                uses.entry(a).or_default().push(if is_exit { Use::Exit } else { Use::Arg(i) });
            }
            for e in &d.succs {
                for (k, a) in e.args.iter().enumerate() {
                    if let EdgeArg::Value(v) = a {
                        let p = f.blocks[e.block].params[k];
                        uses.entry(*v).or_default().push(Use::Param(p));
                    }
                }
            }
        }
    }
    for l in &f.loops {
        if let Some(en) = &l.entry {
            for &v in &en.state {
                uses.entry(v).or_default().push(Use::Full);
            }
        }
    }
    // Greatest fixpoint, by worklist: every int32 value is demanded until
    // a use says otherwise. A value's standing depends on the values its
    // demanded uses produce (an add's result, an edge's param), so losing
    // one re-examines the values that feed it.
    let mut feeds: HashMap<Value, Vec<Value>> = HashMap::new();
    for (&v, us) in &uses {
        for u in us {
            let dep = match *u {
                Use::Arg(i) if arith(&f.insts[i].op) => produced(f, &f.insts[i]),
                Use::Param(p) => Some(p),
                _ => None,
            };
            if let Some(d) = dep {
                feeds.entry(d).or_default().push(v);
            }
        }
    }
    let mut trunc: BTreeSet<Value> = f.values.keys().filter(|&v| is_int(f, v)).collect();
    let use_ok = |trunc: &BTreeSet<Value>, u: &Use| match *u {
        Use::Arg(i) => {
            let d = &f.insts[i];
            match d.op {
                Opcode::I32Bit(_) | Opcode::I32Ushr => true,
                ref op if arith(op) => produced(f, d).map_or(true, |r| trunc.contains(&r)),
                _ => false,
            }
        }
        Use::Param(p) => trunc.contains(&p),
        Use::Full => false,
        // Only a sum or product an exit can recompute: one an add, sub or
        // mul makes directly (not a param, whose producing iteration's
        // operands are gone).
        Use::Exit => false,
    };
    // `use_ok`, with an exit fine for a value the arithmetic makes here.
    let recoverable: BTreeSet<Value> = live
        .iter()
        .flat_map(|&b| f.blocks[b].insts.iter().copied())
        .filter(|&i| {
            matches!(
                f.insts[i].op,
                Opcode::I32Ovf(ArithOp::Add | ArithOp::Sub | ArithOp::Mul)
                    | Opcode::I32Wrap(ArithOp::Add | ArithOp::Sub | ArithOp::Mul)
            )
        })
        .filter_map(|i| produced(f, &f.insts[i]))
        .collect();
    let use_ok = |trunc: &BTreeSet<Value>, v: Value, u: &Use| match *u {
        Use::Exit => recoverable.contains(&v),
        _ => use_ok(trunc, u),
    };
    let mut work: Vec<Value> = trunc.iter().copied().collect();
    while let Some(v) = work.pop() {
        if !trunc.contains(&v) {
            continue;
        }
        let ok = uses.get(&v).map_or(true, |us| us.iter().all(|u| use_ok(&trunc, v, u)));
        if !ok {
            trunc.remove(&v);
            if let Some(fs) = feeds.get(&v) {
                work.extend(fs.iter().copied().filter(|x| trunc.contains(x)));
            }
        }
    }
    // Magnitude bounds, by forward worklist over the adds and params. A
    // bound still growing after a few updates is carried around a loop:
    // unbounded.
    const MAX_UPDATES: u32 = 8;
    let unbounded = TRUNC_MAG_CAP + 1;
    let mut mags: HashMap<Value, u64> = HashMap::new();
    let mut updates: HashMap<Value, u32> = HashMap::new();
    let mag = |mags: &HashMap<Value, u64>, f: &Func, v: Value| -> u64 {
        match (mags.get(&v), f.values[v].ty) {
            (Some(&u), _) => u,
            (None, Type::I32(r)) => r.lo.unsigned_abs().max(r.hi.unsigned_abs()),
            (None, _) => unbounded,
        }
    };
    // Seeded with every add's result and int32 param; a raised bound
    // re-examines the adds and params it flows into.
    let mut work: Vec<Value> = vec![];
    for &b in &live {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            if arith(&d.op) {
                if let Some(r) = produced(f, d) {
                    work.push(r);
                }
            }
        }
    }
    let mut params_in: HashMap<Value, Vec<Value>> = HashMap::new();
    for &b in &live {
        for &i in &f.blocks[b].insts {
            for e in &f.insts[i].succs {
                for (k, a) in e.args.iter().enumerate() {
                    if let EdgeArg::Value(v) = a {
                        let p = f.blocks[e.block].params[k];
                        if is_int(f, p) {
                            params_in.entry(p).or_default().push(*v);
                            work.push(p);
                        }
                    }
                }
            }
        }
    }
    let mut producer: HashMap<Value, Inst> = HashMap::new();
    for &b in &live {
        for &i in &f.blocks[b].insts {
            if arith(&f.insts[i].op) {
                if let Some(r) = produced(f, &f.insts[i]) {
                    producer.insert(r, i);
                }
            }
        }
    }
    while let Some(v) = work.pop() {
        let u = if let Some(&i) = producer.get(&v) {
            let d = &f.insts[i];
            let (x, y) = (mag(&mags, f, d.args[0]), mag(&mags, f, d.args[1]));
            let u = match d.op {
                Opcode::I32Ovf(ArithOp::Mul) | Opcode::I32Wrap(ArithOp::Mul) => x.saturating_mul(y),
                _ => x.saturating_add(y),
            };
            u.min(unbounded)
        } else if let Some(ins) = params_in.get(&v) {
            ins.iter().map(|&x| mag(&mags, f, x)).max().unwrap_or(unbounded)
        } else {
            continue;
        };
        if mags.get(&v).is_some_and(|&o| u <= o) {
            continue;
        }
        let n = updates.entry(v).or_insert(0);
        *n += 1;
        let u = if *n > MAX_UPDATES { unbounded } else { u };
        mags.insert(v, u);
        if let Some(us) = uses.get(&v) {
            for use_ in us {
                match *use_ {
                    Use::Arg(i) if arith(&f.insts[i].op) => {
                        if let Some(r) = produced(f, &f.insts[i]) {
                            work.push(r);
                        }
                    }
                    Use::Param(p) => work.push(p),
                    _ => {}
                }
            }
        }
    }
    // The results to wrap. An exit recomputes the exact value of a wrapped
    // result from its operands, up to `RECOVER_DEPTH` levels deep, so a deeper
    // chain keeps its checks. An addition that keeps its check needs exact
    // operands, so nothing it consumes is wrapped either.
    let mut arith_prod: HashMap<Value, Inst> = HashMap::new();
    for &b in &live {
        for &i in &f.blocks[b].insts {
            if arith(&f.insts[i].op) {
                if let Some(r) = produced(f, &f.insts[i]) {
                    arith_prod.insert(r, i);
                }
            }
        }
    }
    let mut depth: HashMap<Value, u32> = HashMap::new();
    let depth_of = |depth: &HashMap<Value, u32>, v: Value| depth.get(&v).copied().unwrap_or(0);
    for _ in 0..=RECOVER_DEPTH + 1 {
        let mut changed = false;
        for (&r, &i) in &arith_prod {
            let a = &f.insts[i].args;
            let d = (1 + depth_of(&depth, a[0]).max(depth_of(&depth, a[1]))).min(RECOVER_DEPTH + 1);
            if d > depth_of(&depth, r) {
                depth.insert(r, d);
                changed = true;
            }
        }
        for (&p, ins) in &params_in {
            let d = ins.iter().map(|&x| depth_of(&depth, x)).max().unwrap_or(0);
            if d > depth_of(&depth, p) {
                depth.insert(p, d);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut wrapped: BTreeSet<Value> = BTreeSet::new();
    for (&r, &i) in &arith_prod {
        if trunc.contains(&r)
            && range_is_free(f, i)
            && mag(&mags, f, r) <= TRUNC_MAG_CAP
            && depth_of(&depth, r) <= RECOVER_DEPTH
        {
            wrapped.insert(r);
        }
    }
    // Don't wrap a value consumed by an operation that keeps its check,
    // directly or through a param. Repeat until nothing changes.
    loop {
        let mut changed = false;
        for (&r, &i) in &arith_prod {
            if wrapped.contains(&r) {
                continue;
            }
            let mut seen: BTreeSet<Value> = BTreeSet::new();
            let mut stack: Vec<Value> = f.insts[i].args.clone();
            while let Some(x) = stack.pop() {
                if !seen.insert(x) {
                    continue;
                }
                if wrapped.remove(&x) {
                    changed = true;
                }
                if let Some(ins) = params_in.get(&x) {
                    stack.extend(ins.iter().copied());
                }
            }
        }
        if !changed {
            break;
        }
    }
    // Rewrite.
    let mut n = 0;
    for b in live {
        let Some(t) = f.terminator(b) else { continue };
        let d = f.insts[t].clone();
        let Opcode::I32Ovf(a @ (ArithOp::Add | ArithOp::Sub | ArithOp::Mul)) = d.op else {
            continue;
        };
        if ok_output(f, &d.succs[0]).map_or(!range_is_free(f, t), |r| !wrapped.contains(&r)) {
            continue;
        }
        let op = Opcode::I32Wrap(a);
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        let Ok(sig) = signature(&op, &tys, m) else { continue };
        f.blocks[b].insts.pop();
        let (_, rs) = f.add_inst(b, op, d.args.clone(), &[sig.results[0]], vec![]);
        let ok = &d.succs[0];
        let args = ok
            .args
            .iter()
            .map(|x| match x {
                EdgeArg::Out(0) => EdgeArg::Value(rs[0]),
                x => *x,
            })
            .collect();
        f.add_inst(b, Opcode::Jump, vec![], &[], vec![Edge { block: ok.block, args }]);
        n += 1;
    }
    if n > 0 && RECOVER_AT_EXITS {
        recover_at_exits(m, f);
    }
    n
}

/// Whether an exit recomputes the exact value of a wrapped sum or product
/// it holds (so `trunc_demand` may wrap one an exit needs).
const RECOVER_AT_EXITS: bool = true;

/// How deep `recover_at_exits` follows wrapped operands (a deeper chain's
/// exact value could leave a double's exact range; `trunc_demand`'s unit
/// bound already keeps a chain it wraps far shallower).
pub(crate) const RECOVER_DEPTH: u32 = 16;

/// The wrapped arithmetic that makes `v`, if any: an `i32.*.wrap`'s result,
/// or a param whose only way in is a jump passing one (a rewritten check's
/// `ok` param).
fn wrap_recipe(f: &Func, v: Value, preds: &BTreeMap<Block, Vec<Inst>>) -> Option<(ArithOp, Value, Value)> {
    let w = match f.values[v].def {
        ValueDef::Param(b, k) => {
            let &[t] = preds.get(&b)?.as_slice() else { return None };
            let d = &f.insts[t];
            if d.op != Opcode::Jump {
                return None;
            }
            match d.succs[0].args.get(k as usize)? {
                EdgeArg::Value(w) => *w,
                _ => return None,
            }
        }
        _ => v,
    };
    match f.values[w].def {
        ValueDef::Result(i, 0) => match f.insts[i].op {
            Opcode::I32Wrap(op @ (ArithOp::Add | ArithOp::Sub | ArithOp::Mul)) => {
                Some((op, f.insts[i].args[0], f.insts[i].args[1]))
            }
            _ => None,
        },
        _ => None,
    }
}

/// Exits and generator suspensions that hold a wrapped sum or product (one that
/// `trunc_demand` or the builder left unchecked because only ToInt32 sees it,
/// the exit aside) get its exact value
/// instead, recomputed in doubles from the operands just before the exit
/// (as Ion's recover instructions do at a bailout): the int32 operands are
/// exact, a wrapped operand recomputed in turn, and `trunc_demand`'s bounds
/// keep each result within a double's exact range.
fn recover_at_exits(m: &Module, f: &mut Func) {
    let mut preds: BTreeMap<Block, Vec<Inst>> = BTreeMap::new();
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            for e in &f.insts[t].succs {
                preds.entry(e.block).or_default().push(t);
            }
        }
    }
    let live = Cfg::new(f).rpo;
    for b in live {
        let Some(t) = f.terminator(b) else { continue };
        if !matches!(f.insts[t].op, Opcode::Exit { .. } | Opcode::ExitInline { .. } | Opcode::GenSuspend { .. }) {
            continue;
        }
        let args = f.insts[t].args.clone();
        if !args.iter().any(|&a| wrap_recipe(f, a, &preds).is_some()) {
            continue;
        }
        let frame = f.inst_frame[t];
        // Rebuild the block's tail: the recomputations, then the exit.
        f.blocks[b].insts.pop();
        let mut memo: BTreeMap<Value, Value> = BTreeMap::new();
        fn exact(
            m: &Module,
            f: &mut Func,
            b: Block,
            frame: u32,
            v: Value,
            depth: u32,
            preds: &BTreeMap<Block, Vec<Inst>>,
            memo: &mut BTreeMap<Value, Value>,
        ) -> Value {
            if let Some(&x) = memo.get(&v) {
                return x;
            }
            let push = |f: &mut Func, op: Opcode, args: Vec<Value>| -> Value {
                let tys: Vec<Type> = args.iter().map(|&a| f.values[a].ty).collect();
                let t = signature(&op, &tys, m).ok().and_then(|s| s.results.first().copied()).unwrap_or(Type::F64_TOP);
                let (i, r) = f.add_inst(b, op, args, &[t], vec![]);
                f.inst_frame[i] = frame;
                r[0]
            };
            let x = match wrap_recipe(f, v, preds).filter(|_| depth < RECOVER_DEPTH) {
                Some((op, a, c)) => {
                    let ea = exact(m, f, b, frame, a, depth + 1, preds, memo);
                    let ec = exact(m, f, b, frame, c, depth + 1, preds, memo);
                    let fo = match op {
                        ArithOp::Add => crate::mir::ops::F64Op::Add,
                        ArithOp::Sub => crate::mir::ops::F64Op::Sub,
                        _ => crate::mir::ops::F64Op::Mul,
                    };
                    push(f, Opcode::F64Arith(fo), vec![ea, ec])
                }
                None => push(f, Opcode::I32ToF64, vec![v]),
            };
            memo.insert(v, x);
            x
        }
        let mut new_args = args.clone();
        for (k, &a) in args.iter().enumerate() {
            if wrap_recipe(f, a, &preds).is_some() {
                new_args[k] = exact(m, f, b, frame, a, 0, &preds, &mut memo);
            }
        }
        f.insts[t].args = new_args;
        f.blocks[b].insts.push(t);
    }
}

/// Run the passes to a fixpoint: each folded guard leaves its `ok`
/// block's param a copy of a known value, which exposes the next guard
/// on it to folding. Returns how many guards folded.
pub fn optimize(m: &Module, f: &mut Func) -> usize {
    // Once, first: an overflow check it removes is a guard the rest
    // then need not keep in their dataflow.
    if INT_RANGES {
        onramp_ranges(m, f);
        narrow_ints(m, f);
    }
    let mut total = if TRUNC_DEMAND { trunc_demand(m, f) } else { 0 };
    // A loop's entry state, as values: its preheader's params now, which
    // `forward_params` may replace by the values every edge passes (a
    // preheader with one way in), and value numbering by earlier equals.
    for l in &mut f.loops {
        if let Some(e) = l.entry.as_mut() {
            if e.state.is_empty() {
                e.state = f.blocks[l.preheader].params.clone();
            }
        }
    }
    let mut promoted = false;
    let mut pea_done = false;
    let mut sunk_new = false;
    loop {
        // Before the passes that value-number and hoist reads: a receiver
        // proven by an earlier round's folding makes more loads slot
        // reads.
        total += canon_loads(m, f) + if CANON_STORES { canon_stores(m, f) } else { 0 };
        // First: a loop's invariant values reach its body through params
        // until forwarded, and `hoist_guards` needs them as they are.
        forward_params(m, f);
        // Again each round: a check `fold_ints` removed was an exit
        // holding values, which may now only reach ToInt32.
        if TRUNC_DEMAND && INT_RANGES {
            total += trunc_demand(m, f);
        }
        let n = fold_guards(m, f)
            + forward_actuals(f)
            + fold_restamps(m, f)
            + if MEM_VN { crate::mir::mem::mem_vn(m, f) } else { 0 }
            + if SROA { crate::mir::mem::sroa(m, f) } else { 0 }
            + fold_unbox(f)
            + fold_to_int32(f)
            + {
                // Types only (it changes no instruction): what forwarding
                // sharpened reaches the params, for `fold_ints`.
                if INT_RANGES {
                    narrow_ints(m, f);
                }
                fold_ints(m, f)
            }
            + if GVN { gvn(m, f) } else { 0 }
            + if LICM { licm(m, f) } else { 0 }
            + if HOIST_GUARDS { hoist_guards(m, f) } else { 0 }
            + if HOIST_READS { hoist_reads(m, f) } else { 0 };
        forward_params(m, f);
        let threaded = if THREAD_JUMPS { thread_jumps(m, f) } else { 0 };
        total += n;
        if n == 0 && threaded == 0 {
            // Then, once each, partial escape analysis and loop-carried
            // caching (neither must see its own materializations,
            // write-backs and reloads as accesses), and the passes again.
            if SINK_NEW && !sunk_new {
                sunk_new = true;
                let p = crate::mir::sink_new::sink_new(m, f);
                if p > 0 {
                    total += p;
                    continue;
                }
            }
            if PEA && !pea_done {
                pea_done = true;
                let p = crate::mir::pea::pea(m, f);
                if p > 0 {
                    total += p;
                    continue;
                }
            }
            if PROMOTE && !promoted {
                promoted = true;
                let p = crate::mir::promote::promote_all(m, f);
                if p > 0 {
                    total += p;
                    continue;
                }
            }
            // After them, when the reads that could be shared have been.
            // Only these passes have something to do after it.
            if REJOIN_PROOFS {
                let p = crate::mir::rejoin::reuse_layout_tests(m, f);
                if p > 0 {
                    total += p + fold_guards(m, f);
                    forward_params(m, f);
                    if THREAD_JUMPS {
                        total += thread_jumps(m, f);
                    }
                }
            }
            if SINK_TO_EXITS {
                total += sink_to_exits(f);
            }
            total += remove_unused(m, f);
            return total;
        }
    }
}

/// Removes the ops without effects whose results are unused, and then the ones
/// that only they used. Without this, those that lower to a call would run.
/// Returns how many were removed.
pub fn remove_unused(m: &Module, f: &mut Func) -> usize {
    let mut uses: HashMap<Value, usize> = HashMap::new();
    let mut unused: Vec<Inst> = vec![];
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            for &v in d.args.iter().chain(d.succs.iter().flat_map(|e| &e.args).filter_map(|a| match a {
                EdgeArg::Value(v) => Some(v),
                EdgeArg::Out(_) => None,
            })) {
                *uses.entry(v).or_default() += 1;
            }
        }
    }
    for &v in f.loops.iter().flat_map(|l| &l.entry).flat_map(|e| &e.state) {
        *uses.entry(v).or_default() += 1;
    }
    let removable = |f: &Func, uses: &HashMap<Value, usize>, i: Inst| {
        let d = &f.insts[i];
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        !d.results.is_empty()
            && d.succs.is_empty()
            && d.results.iter().all(|r| uses.get(r).is_none_or(|&n| n == 0))
            && effects(&d.op, &tys, m).is_pure()
    };
    for &b in &f.layout {
        unused.extend(f.blocks[b].insts.iter().copied().filter(|&i| removable(f, &uses, i)));
    }
    let mut gone: BTreeSet<Inst> = BTreeSet::new();
    while let Some(i) = unused.pop() {
        if !gone.insert(i) {
            continue;
        }
        for &v in &f.insts[i].args {
            *uses.get_mut(&v).unwrap() -= 1;
            if let ValueDef::Result(def, _) = f.values[v].def {
                if removable(f, &uses, def) {
                    unused.push(def);
                }
            }
        }
    }
    for &i in &gone {
        for r in f.insts[i].results.clone() {
            f.values[r].def = ValueDef::Unused;
        }
    }
    if !gone.is_empty() {
        for b in f.layout.clone() {
            f.blocks[b].insts.retain(|i| !gone.contains(i));
        }
    }
    gone.len()
}

/// Whether `rejoin::reuse_layout_tests` runs.
const REJOIN_PROOFS: bool = true;

/// `store_field`s that cannot demote become `store_slot`s.
const CANON_STORES: bool = true;

/// Loop-carried caching of closure variables (`promote`).
const PROMOTE: bool = true;

/// `load_field` through a receiver whose type proves the field's slot
/// (`ops::slot_of`) lowers to one load and a branch to `ok_clean`; its
/// `ok_dirty` and `err` edges are dead, and so are the retaining
/// `frame.store`s before it. It becomes `load_slot` and a jump
/// to the clean successor with its value, which the value-numbering and
/// hoisting passes treat as a pure read (MIR-MEMORY.md §1.1). Returns how
/// many it rewrote.
pub fn canon_loads(m: &Module, f: &mut Func) -> usize {
    let mut n = 0;
    for b in f.layout.clone() {
        let Some(t) = f.terminator(b) else { continue };
        let Opcode::LoadField(name) = f.insts[t].op else { continue };
        let d = f.insts[t].clone();
        let Some(o) = f.values[d.args[0]].ty.obj_info().copied() else { continue };
        if crate::mir::ops::slot_of(&o, name, m).is_none() {
            continue;
        }
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        let Ok(sig) = signature(&Opcode::LoadSlot(name), &tys, m) else { continue };
        let frame = f.inst_frame[t];
        f.blocks[b].insts.pop();
        // The retaining stores the builder put before the load for its GC
        // point (`retain_locals`): a slot read has none. (The lowering
        // dropped them unwritten after a load that did not call.)
        while let Some(&i) = f.blocks[b].insts.last() {
            if !matches!(f.insts[i].op, Opcode::FrameStore(_)) {
                break;
            }
            f.blocks[b].insts.pop();
        }
        let (l, rs) = f.add_inst(b, Opcode::LoadSlot(name), d.args.clone(), &sig.results, vec![]);
        let clean = &d.succs[0];
        let args = clean
            .args
            .iter()
            .map(|a| match a {
                EdgeArg::Out(0) => EdgeArg::Value(rs[0]),
                a => *a,
            })
            .collect();
        let (j, _) = f.add_inst(b, Opcode::Jump, vec![], &[], vec![Edge { block: clean.block, args }]);
        f.inst_frame[l] = frame;
        f.inst_frame[j] = frame;
        n += 1;
    }
    n
}

/// `store_field` of a value conforming to its field's claim through a
/// receiver whose type proves the slot and TYPES cannot demote: its dirty
/// and err edges are dead. It becomes `store_slot` and a jump to the clean
/// successor, a plain write of its field (as `canon_loads` for reads).
/// Returns how many it rewrote.
pub fn canon_stores(m: &Module, f: &mut Func) -> usize {
    let mut n = 0;
    for b in f.layout.clone() {
        let Some(t) = f.terminator(b) else { continue };
        let Opcode::StoreField(name) = f.insts[t].op else { continue };
        let d = f.insts[t].clone();
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        if signature(&Opcode::StoreSlot(name), &tys, m).is_err() {
            continue;
        }
        let frame = f.inst_frame[t];
        f.blocks[b].insts.pop();
        // Its retaining stores (`retain_locals`): a slot write has no GC
        // point.
        while let Some(&i) = f.blocks[b].insts.last() {
            if !matches!(f.insts[i].op, Opcode::FrameStore(_)) {
                break;
            }
            f.blocks[b].insts.pop();
        }
        let (s, _) = f.add_inst(b, Opcode::StoreSlot(name), d.args.clone(), &[], vec![]);
        let (j, _) = f.add_inst(b, Opcode::Jump, vec![], &[], vec![d.succs[0].clone()]);
        f.inst_frame[s] = frame;
        f.inst_frame[j] = frame;
        n += 1;
    }
    n
}

/// Whether `mem::mem_vn` runs.
const MEM_VN: bool = true;

/// Whether `mem::sroa` runs.
const SROA: bool = true;

/// Whether `sink_new::sink_new` runs (a constructed object made at its stamp).
const SINK_NEW: bool = true;

/// Whether `pea::pea` runs (literal objects virtual until they escape).
const PEA: bool = true;

/// `unbox` of a `box` (through `weaken`s) is the boxed value itself,
/// where its type is the unbox's result or stronger and has no killable
/// component (MIR-MEMORY.md §3.4):
/// what forwarding and scalar replacement leave where a stored field was
/// boxed and a load of it unboxed. Returns how many it removed.
pub fn fold_unbox(f: &mut Func) -> usize {
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            if !matches!(d.op, Opcode::Unbox(_)) {
                continue;
            }
            let mut a = d.args[0];
            for _ in 0..8 {
                match f.values[a].def {
                    ValueDef::Result(j, 0) if f.insts[j].op == Opcode::Weaken => a = f.insts[j].args[0],
                    _ => break,
                }
            }
            let ValueDef::Result(j, 0) = f.values[a].def else { continue };
            if !matches!(f.insts[j].op, Opcode::Box | Opcode::BoxDouble) {
                continue;
            }
            let x = f.insts[j].args[0];
            let (xt, rt) = (f.values[x].ty, f.values[d.results[0]].ty);
            // Not a value with a killable component (a layout claim): a
            // fence between the box and the unbox may have ended it, and
            // boxing it is how the builder drops it across one.
            if (xt == rt || is_subtype(&xt, &rt)) && xt.killable_components().is_empty() {
                subst.insert(d.results[0], x);
            }
        }
    }
    replace_values(f, &subst)
}

/// The raw number that `v` is the box of, through `weaken`s, or `v` itself if it
/// is one.
fn raw_number(f: &Func, mut v: Value) -> Option<Value> {
    loop {
        if matches!(f.values[v].ty, Type::I32(_) | Type::Int(_) | Type::F64(_)) {
            return Some(v);
        }
        let ValueDef::Result(i, 0) = f.values[v].def else { return None };
        if !matches!(f.insts[i].op, Opcode::Weaken | Opcode::Box | Opcode::BoxDouble) {
            return None;
        }
        v = f.insts[i].args[0];
    }
}

/// `to_int32` of a number that was converted from an int32 or an int takes that
/// instead, and so does `unbox.to_int32` of a boxed number. Returns how many it
/// changed.
pub fn fold_to_int32(f: &mut Func) -> usize {
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    let mut n = 0;
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let op = f.insts[i].op;
            if !matches!(op, Opcode::ToInt32 | Opcode::Unbox(UnboxKind::ToInt32)) {
                continue;
            }
            let Some(mut x) = raw_number(f, f.insts[i].args[0]) else { continue };
            if let ValueDef::Result(j, 0) = f.values[x].def {
                if matches!(f.insts[j].op, Opcode::I32ToF64 | Opcode::IntToF64) {
                    x = f.insts[j].args[0];
                }
            }
            if let Type::I32(_) = f.values[x].ty {
                subst.insert(f.insts[i].results[0], x);
            } else if op != Opcode::ToInt32 || x != f.insts[i].args[0] {
                f.insts[i].op = Opcode::ToInt32;
                f.insts[i].args = vec![x];
                n += 1;
            }
        }
    }
    n + replace_values(f, &subst)
}

/// Integer ops whose operands' types (sharpened since the builder, by
/// forwarding and scalar replacement) decide them (§10.6): a checked
/// `i32.*.ovf` that cannot fail is the unchecked `.wrap`, and a pure int32
/// op whose result's range is one value is that constant. Returns how
/// many it rewrote.
pub fn fold_ints(m: &Module, f: &mut Func) -> usize {
    let mut n = 0;
    for b in f.layout.clone() {
        for i in f.blocks[b].insts.clone() {
            let d = f.insts[i].clone();
            let range = |v: Value| match f.values[v].ty {
                Type::I32(r) => Some(r),
                _ => None,
            };
            match d.op {
                Opcode::I32Ovf(op) => {
                    let (Some(x), Some(y)) = (range(d.args[0]), range(d.args[1])) else { continue };
                    let Some(r) = crate::mir::ops::i32_exact(op, x, y) else { continue };
                    let frame = f.inst_frame[i];
                    f.blocks[b].insts.pop();
                    let (w, rs) = f.add_inst(b, Opcode::I32Wrap(op), d.args.clone(), &[Type::I32(r)], vec![]);
                    let ok = &d.succs[0];
                    let args = ok
                        .args
                        .iter()
                        .map(|a| match a {
                            EdgeArg::Out(0) => EdgeArg::Value(rs[0]),
                            a => *a,
                        })
                        .collect();
                    let (j, _) = f.add_inst(b, Opcode::Jump, vec![], &[], vec![Edge { block: ok.block, args }]);
                    f.inst_frame[w] = frame;
                    f.inst_frame[j] = frame;
                    n += 1;
                }
                Opcode::I32Wrap(_) | Opcode::I32Bit(_) => {
                    let r = d.results[0];
                    // A result declared wider than its rule gives: the
                    // rule's (sharper) type.
                    let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
                    let Ok(sig) = signature(&d.op, &tys, m) else { continue };
                    let Type::I32(rr) = sig.results[0] else { continue };
                    if rr.lo == rr.hi {
                        f.insts[i].op = Opcode::ConstI32(i32::try_from(rr.lo).unwrap());
                        f.insts[i].args.clear();
                        f.values[r].ty = Type::I32(rr);
                        n += 1;
                    } else if is_subtype(&Type::I32(rr), &f.values[r].ty) && Type::I32(rr) != f.values[r].ty {
                        f.values[r].ty = Type::I32(rr);
                    }
                }
                _ => {}
            }
        }
    }
    n
}

/// Whether `thread_jumps` runs.
const THREAD_JUMPS: bool = true;

/// What edge `k` of terminator `t` kills, if it is a fence.
pub(crate) fn edge_kill(m: &Module, f: &Func, t: Inst, k: usize) -> Option<KillPattern> {
    let d = &f.insts[t];
    let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
    let fx = effects(&d.op, &tys, m);
    d.op.roles().get(k).map(|&r| d.op.kill_on(&fx, r)).filter(|kill| !kill.is_empty())
}

/// Jump threading: an edge into a block that computes nothing but
/// constants and weakenings and ends in a `jump`, or in a `br` whose
/// condition that edge makes a constant, goes straight to where that
/// block would send it, the block's own instructions copied along. The
/// builder's boolean diamonds (`x != null`, `!c`, a tag test's merge) then
/// branch where they test instead of materializing a bool for a later
/// branch. An edge is never threaded into a loop header, a loop's
/// preheader or a root, so loops keep their shape. Returns how many edges moved.
pub fn thread_jumps(m: &Module, f: &mut Func) -> usize {
    let mut fixed: BTreeSet<Block> = f.roots.iter().map(|r| r.block).collect();
    for l in &f.loops {
        fixed.insert(l.header);
        fixed.insert(l.preheader);
    }
    let copyable = |op: &Opcode| {
        matches!(
            op,
            Opcode::ConstVal(_)
                | Opcode::ConstI32(_)
                | Opcode::ConstF64(_)
                | Opcode::ConstBool(_)
                | Opcode::Weaken
        )
    };
    let const_bool = |f: &Func, v: Value| match f.values[v].def {
        ValueDef::Result(i, 0) => match f.insts[i].op {
            Opcode::ConstBool(c) => Some(c),
            _ => None,
        },
        _ => None,
    };
    // A block is skipped only where nothing it defines is used past it:
    // the edges that bypass it would leave such a use undominated.
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    let mut escapes: BTreeSet<Block> = BTreeSet::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            let edge_vals = d.succs.iter().flat_map(|e| {
                e.args.iter().filter_map(|a| match a {
                    EdgeArg::Value(v) => Some(*v),
                    EdgeArg::Out(_) => None,
                })
            });
            for v in d.args.iter().copied().chain(edge_vals) {
                if let Some(db) = def_block(f, v, &inst_block) {
                    if db != b {
                        escapes.insert(db);
                    }
                }
            }
        }
    }
    let mut moved = 0;
    for p in f.layout.clone() {
        let Some(t) = f.terminator(p) else { continue };
        for k in 0..f.insts[t].succs.len() {
            for _ in 0..16 {
                let e = f.insts[t].succs[k].clone();
                let b = e.block;
                if b == p || fixed.contains(&b) || escapes.contains(&b) {
                    break;
                }
                let insts = f.blocks[b].insts.clone();
                let Some((&bt, body)) = insts.split_last() else { break };
                if !body.iter().all(|&i| copyable(&f.insts[i].op)) {
                    break;
                }
                // What each of `b`'s params and results is on this edge.
                let mut map: BTreeMap<Value, EdgeArg> = BTreeMap::new();
                for (&q, &a) in f.blocks[b].params.iter().zip(&e.args) {
                    map.insert(q, a);
                }
                let bd = f.insts[bt].clone();
                let next = match bd.op {
                    Opcode::Jump => bd.succs[0].clone(),
                    Opcode::Br => {
                        let c = match map.get(&bd.args[0]) {
                            Some(EdgeArg::Value(v)) => const_bool(f, *v),
                            Some(EdgeArg::Out(_)) => None,
                            None => const_bool(f, bd.args[0]),
                        };
                        match c {
                            Some(true) => bd.succs[0].clone(),
                            Some(false) => bd.succs[1].clone(),
                            None => break,
                        }
                    }
                    _ => break,
                };
                if next.block == b || fixed.contains(&next.block) {
                    break;
                }
                // Keep every output the edge carries (a guard's proof is
                // what later folding finds it by).
                let outs_in: BTreeSet<u32> = e
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        EdgeArg::Out(n) => Some(*n),
                        EdgeArg::Value(_) => None,
                    })
                    .collect();
                let outs_on: BTreeSet<u32> = next
                    .args
                    .iter()
                    .filter_map(|a| match a {
                        EdgeArg::Value(v) => match map.get(v) {
                            Some(EdgeArg::Out(n)) => Some(*n),
                            _ => None,
                        },
                        EdgeArg::Out(_) => None,
                    })
                    .collect();
                if outs_in != outs_on {
                    break;
                }
                // The edge can't pass a value to a param that claims a fact
                // killed on the edge.
                if let Some(kill) = edge_kill(m, f, t, k) {
                    let claimed = next.args.iter().zip(&f.blocks[next.block].params).any(|(a, &q)| {
                        let out = matches!(a, EdgeArg::Value(v) if matches!(map.get(v), Some(EdgeArg::Out(_))));
                        !out && kill.matches(&f.values[q].ty)
                    });
                    if claimed {
                        break;
                    }
                }
                // Copy the block's instructions the new edge needs into
                // `p`, before its terminator, in order.
                let mut need: BTreeSet<Value> = BTreeSet::new();
                for a in &next.args {
                    if let EdgeArg::Value(v) = a {
                        need.insert(*v);
                    }
                }
                let mut ok = true;
                let mut copies: Vec<(Inst, Value)> = vec![];
                for &i in body.iter().rev() {
                    let r = f.insts[i].results[0];
                    if !need.contains(&r) {
                        continue;
                    }
                    for &a in &f.insts[i].args {
                        match map.get(&a) {
                            Some(EdgeArg::Out(_)) => ok = false,
                            _ => {
                                need.insert(a);
                            }
                        }
                    }
                    copies.push((i, r));
                }
                // A weakening copied before a fence would be live across
                // it: only before a terminator that kills nothing.
                let quiet = matches!(f.insts[t].op, Opcode::Jump | Opcode::Br) || is_guard(&f.insts[t].op);
                if !ok || (!quiet && copies.iter().any(|&(i, _)| f.insts[i].op == Opcode::Weaken)) {
                    break;
                }
                // A value made in the block of an `exit.inline` can't be passed
                // on its edges (`verify::inline_exits`).
                if matches!(f.insts[t].op, Opcode::ExitInline { .. }) && !copies.is_empty() {
                    break;
                }
                copies.reverse();
                for (i, r) in copies {
                    let d = f.insts[i].clone();
                    let args: Vec<Value> = d
                        .args
                        .iter()
                        .map(|a| match map.get(a) {
                            Some(EdgeArg::Value(v)) => *v,
                            _ => *a,
                        })
                        .collect();
                    let ty = f.values[r].ty;
                    let n = f.insts.push(crate::mir::func::InstData {
                        op: d.op.clone(),
                        args,
                        results: vec![],
                        succs: vec![],
                        attach: None,
                    });
                    let nv = f.values.push(crate::mir::func::ValueData {
                        def: ValueDef::Result(n, 0),
                        ty,
                    });
                    f.insts[n].results = vec![nv];
                    let at = f.blocks[p].insts.len() - 1;
                    f.blocks[p].insts.insert(at, n);
                    map.insert(r, EdgeArg::Value(nv));
                }
                let args = next
                    .args
                    .iter()
                    .map(|a| match a {
                        EdgeArg::Value(v) => map.get(v).copied().unwrap_or(*a),
                        EdgeArg::Out(_) => unreachable!("a jump or br has no outputs"),
                    })
                    .collect();
                f.insts[t].succs[k] = Edge {
                    block: next.block,
                    args,
                };
                moved += 1;
            }
        }
    }
    moved
}

/// Replace each param of a (non-root) block that every incoming edge
/// passes the same value (or the param itself, around a loop) by that
/// value, when it is a value (not a terminator output). The value's type
/// is at most the param's, so every use stays well-typed. Not across a
/// fence edge that kills a component of the value's type: that param is
/// what weakens it (§5's fence rule). To a fixpoint: forwarding one param
/// can make another redundant.
pub fn forward_params(m: &Module, f: &mut Func) {
    forward_params_only(m, f);
    if PRUNE_DEAD_PARAMS {
        prune_dead_params(f);
    }
}

/// Drop block params nothing reads (`prune_dead_params`).
const PRUNE_DEAD_PARAMS: bool = true;

/// Remove the params of (non-root) blocks that no instruction, edge or loop
/// entry state uses and every incoming edge passes a value (not a
/// terminator's output), with their incoming edges' args, to a fixpoint
/// (dropping an edge arg can leave the param it came from unused). A pass
/// that adds params wherever a value may be needed (`pea`'s object on every
/// block of its real part) leaves one where its incoming values differ but
/// nothing reads it, and `forward_params` keeps any param whose edges
/// disagree. Such a param on a shared throw block makes it a block with
/// params, so the validator holds its uses to the fences of every `err`
/// edge into it (§5.3). A loop's header and preheader keep theirs: the
/// preheader's are the loop's entry slots by position.
fn prune_dead_params(f: &mut Func) {
    let mut keep: BTreeSet<Block> = f.roots.iter().map(|r| r.block).collect();
    for l in &f.loops {
        keep.insert(l.header);
        keep.insert(l.preheader);
    }
    let mut incoming: BTreeMap<Block, Vec<(Inst, usize)>> = BTreeMap::new();
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            for (k, e) in f.insts[t].succs.iter().enumerate() {
                incoming.entry(e.block).or_default().push((t, k));
            }
        }
    }
    loop {
        let mut used: BTreeSet<Value> = BTreeSet::new();
        for &b in &f.layout {
            for &i in &f.blocks[b].insts {
                let d = &f.insts[i];
                used.extend(d.args.iter().copied());
                for e in &d.succs {
                    for a in &e.args {
                        if let EdgeArg::Value(v) = a {
                            used.insert(*v);
                        }
                    }
                }
            }
        }
        for l in &f.loops {
            if let Some(e) = &l.entry {
                used.extend(e.state.iter().copied());
            }
        }
        let mut changed = false;
        for &b in &f.layout {
            if keep.contains(&b) {
                continue;
            }
            let params = f.blocks[b].params.clone();
            let inc = incoming.get(&b).map_or(&[][..], |v| &v[..]);
            // A terminator's output stays even unused: a later guard of
            // the same value folds into it (`fold_guards`).
            let passed = |n: usize| inc.iter().all(|&(t, k)| matches!(f.insts[t].succs[k].args[n], EdgeArg::Value(_)));
            let dead: Vec<usize> = (0..params.len()).filter(|&n| !used.contains(&params[n]) && passed(n)).collect();
            if dead.is_empty() {
                continue;
            }
            changed = true;
            let live = |n: &usize| !dead.contains(n);
            f.blocks[b].params = params.iter().enumerate().filter(|(n, _)| live(n)).map(|(_, &p)| p).collect();
            for &(t, k) in incoming.get(&b).map_or(&[][..], |v| &v[..]) {
                let args = std::mem::take(&mut f.insts[t].succs[k].args);
                f.insts[t].succs[k].args =
                    args.into_iter().enumerate().filter(|(n, _)| live(n)).map(|(_, a)| a).collect();
            }
            for &n in &dead {
                f.values[params[n]].def = ValueDef::Unused;
            }
            for (n, &p) in f.blocks[b].params.clone().iter().enumerate() {
                f.values[p].def = ValueDef::Param(b, n as u32);
            }
        }
        if !changed {
            break;
        }
    }
}

fn forward_params_only(m: &Module, f: &mut Func) {
    let roots: BTreeSet<Block> = f.roots.iter().map(|r| r.block).collect();
    let mut incoming: BTreeMap<Block, Vec<(Inst, usize)>> = BTreeMap::new();
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            for (k, e) in f.insts[t].succs.iter().enumerate() {
                incoming.entry(e.block).or_default().push((t, k));
            }
        }
    }
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    let resolve = |subst: &BTreeMap<Value, Value>, mut v: Value| {
        while let Some(&w) = subst.get(&v) {
            v = w;
        }
        v
    };
    loop {
        let mut changed = false;
        for &b in &f.layout {
            if roots.contains(&b) {
                continue;
            }
            let Some(inc) = incoming.get(&b) else { continue };
            let params = f.blocks[b].params.clone();
            let mut drop = vec![];
            for (n, &p) in params.iter().enumerate() {
                let mut only: Option<Value> = None;
                let mut ok = true;
                for &(t, k) in inc {
                    match f.insts[t].succs[k].args[n] {
                        EdgeArg::Value(v) => {
                            let v = resolve(&subst, v);
                            if v == p {
                                continue;
                            }
                            if fence_kills(m, f, t, k, v) {
                                ok = false;
                                break;
                            }
                            if only.is_some_and(|o| o != v) {
                                ok = false;
                                break;
                            }
                            only = Some(v);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if let (true, Some(v)) = (ok, only) {
                    subst.insert(p, v);
                    drop.push(n);
                }
            }
            if drop.is_empty() {
                continue;
            }
            changed = true;
            let keep = |n: &usize| !drop.contains(n);
            f.blocks[b].params = params
                .iter()
                .enumerate()
                .filter(|(n, _)| keep(n))
                .map(|(_, &p)| p)
                .collect();
            for &(t, k) in inc {
                let args = std::mem::take(&mut f.insts[t].succs[k].args);
                f.insts[t].succs[k].args = args
                    .into_iter()
                    .enumerate()
                    .filter(|(n, _)| keep(n))
                    .map(|(_, a)| a)
                    .collect();
            }
            for (n, &p) in f.blocks[b].params.clone().iter().enumerate() {
                f.values[p].def = ValueDef::Param(b, n as u32);
            }
        }
        if !changed {
            break;
        }
    }
    if subst.is_empty() {
        return;
    }
    let resolve = |mut v: Value| {
        while let Some(&w) = subst.get(&v) {
            v = w;
        }
        v
    };
    let insts: Vec<Inst> = f
        .layout
        .iter()
        .flat_map(|&b| f.blocks[b].insts.clone())
        .collect();
    for i in insts {
        let d = &mut f.insts[i];
        for a in &mut d.args {
            *a = resolve(*a);
        }
        for e in &mut d.succs {
            for a in &mut e.args {
                if let EdgeArg::Value(v) = a {
                    *v = resolve(*v);
                }
            }
        }
    }
    for l in &mut f.loops {
        if let Some(e) = l.entry.as_mut() {
            for v in &mut e.state {
                *v = resolve(*v);
            }
        }
    }
    for p in subst.keys() {
        f.values[*p].def = ValueDef::Unused;
    }
}

/// Guard folding (§10.1). A guard is redundant when:
/// - **by type:** its operand's type already proves it; or
/// - **by availability:** the same guard on the same operand succeeded on
///   every path to it, with no fence since that kills its output's type,
///   and that guard's output dominates it.
///
/// Either way it becomes a `jump` to its `ok` successor carrying the
/// known value (unboxed first when the guard would unbox). Its `fail`
/// edge goes away. Returns how many guards folded. The validator checks
/// the result.
pub fn fold_guards(m: &Module, f: &mut Func) -> usize {
    let cfg = Cfg::new(f);
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    // Available guards on block entry, by forward dataflow. `None` is
    // "not yet computed" (top); roots start empty.
    let mut avail_in: BTreeMap<Block, Option<HashMap<GuardKey, Value>>> = BTreeMap::new();
    for r in &f.roots {
        avail_in.insert(r.block, Some(proven_params(f, r.block).collect()));
    }
    // Drops the facts that `i` ends wherever it goes on, and returns its
    // effects.
    let pass = |f: &Func, i: Inst, cur: &mut HashMap<GuardKey, Value>| {
        let d = &f.insts[i];
        let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
        let fx = effects(&d.op, &tys, m);
        if d.op.kill_site(&fx) == KillSite::Op {
            cur.retain(|_, v| !fx.kill.matches(&f.values[*v].ty));
        }
        // A fuse can blow wherever JS runs, and blowing one bumps no
        // epoch: its check is not kept across such an op, clean edge
        // or not.
        if fx.may_run_js {
            cur.retain(|(op, _), _| !matches!(op, Opcode::CheckFuse(_) | Opcode::CheckBinding(..)));
        }
        // A method's holder property may change by any write, script or
        // not (a data store to the holder runs none).
        if fx.may_run_js || !fx.writes.is_empty() || !fx.kill.is_empty() {
            cur.retain(|(op, _), _| !matches!(op, Opcode::MethodLoad { .. }));
        }
        if let Opcode::Restamp(r) = d.op {
            cur.retain(|_, v| !m.restamp_ends(r, &f.values[*v].ty));
        }
        fx
    };
    // The facts at the terminator of `b`.
    let at_end = |f: &Func, b: Block, mut cur: HashMap<GuardKey, Value>| {
        if let Some((_, before)) = f.blocks[b].insts.split_last() {
            for &i in before {
                pass(f, i, &mut cur);
            }
        }
        cur
    };
    let edge_out = |f: &Func, b: Block, avail: &HashMap<GuardKey, Value>| {
        // What each successor edge of `b` hands on.
        let mut out: Vec<(Block, HashMap<GuardKey, Value>)> = vec![];
        let mut cur = at_end(f, b, avail.clone());
        let Some(&i) = f.blocks[b].insts.last() else { return out };
        let d = &f.insts[i];
        let fx = pass(f, i, &mut cur);
        for (role, e) in f.succ_edges(i) {
            let mut a = cur.clone();
            let kill = d.op.kill_on(&fx, role);
            if !kill.is_empty() {
                a.retain(|_, v| !kill.matches(&f.values[*v].ty));
            }
            if role == SuccRole::Ok && is_guard(&d.op) {
                if let Some(v) = ok_output(f, e) {
                    a.insert((d.op, guard_arg(f, d)), v);
                }
            }
            out.push((e.block, a));
        }
        out
    };
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &cfg.rpo {
            let Some(Some(inb)) = avail_in.get(&b).cloned() else {
                continue;
            };
            for (s, a) in edge_out(f, b, &inb) {
                let mut merged = match avail_in.get(&s).cloned().flatten() {
                    None if !f.roots.iter().any(|r| r.block == s) => a,
                    None => HashMap::new(),
                    Some(old) => old
                        .into_iter()
                        .filter(|(k, v)| a.get(k) == Some(v))
                        .collect(),
                };
                merged.extend(proven_params(f, s));
                if avail_in.get(&s).cloned().flatten().as_ref() != Some(&merged) {
                    avail_in.insert(s, Some(merged));
                    changed = true;
                }
            }
        }
    }
    // Rewrite.
    let mut folded = 0;
    for &b in &cfg.rpo.clone() {
        let Some(t) = f.terminator(b) else { continue };
        let d = f.insts[t].clone();
        if !is_guard(&d.op) {
            continue;
        }
        let x = d.args.first().copied();
        let ok = d.succs[0].clone();
        let Some(outp) = ok_output(f, &ok) else {
            continue;
        };
        let want = f.values[outp].ty;
        // Never by type: the operand has none of the tags that pass.
        let fail = d.succs[1].clone();
        if matches!((d.op, x.map(|x| f.values[x].ty)), (Opcode::GuardTags(t), Some(Type::Val(v))) if v.tags.intersect(t).is_empty())
            && !fail.args.iter().any(|a| matches!(a, EdgeArg::Out(_)))
        {
            f.blocks[b].insts.pop();
            f.add_inst(b, Opcode::Jump, vec![], &[], vec![fail]);
            folded += 1;
            continue;
        }
        // By type: the operand's own type proves the guard.
        let by_type: Option<(Option<Opcode>, Type)> = match x.map(|x| (x, f.values[x].ty)) {
            None => None,
            Some((_, xt)) => match signature(&d.op, &[xt], m) {
            Ok(sig) => {
                let out = sig.outputs[0];
                match d.op {
                    Opcode::GuardUnbox(k) => {
                        let unbox = signature(&Opcode::Unbox(k), &[xt], m).ok();
                        unbox.map(|s| (Some(Opcode::Unbox(k)), s.results[0]))
                    }
                    _ if is_subtype(&xt, &out) || xt == out => Some((None, xt)),
                    _ => None,
                }
            }
            Err(_) => None,
            },
        };
        let from_type = by_type.is_some() && x.is_some();
        let known: Option<(Option<Opcode>, Value, Type)> = match (by_type, x) {
            (Some((op, t)), Some(x)) => Some((op, x, t)),
            _ => {
                // The same guard, or one of its kind on the same value
                // whose output implies this one's (a layout within the
                // range guarded here).
                let avail = at_end(f, b, avail_in.get(&b).cloned().flatten().unwrap_or_default());
                let cx = guard_arg(f, &d);
                let mut hits: Vec<Value> = avail
                    .iter()
                    .filter(|((op, y), v1)| {
                        *y == cx
                            && (*op == d.op
                                || (*op == PROVEN
                                    && matches!(d.op, Opcode::GuardLayout { .. })
                                    && is_subtype(&f.values[**v1].ty, &want))
                                || (std::mem::discriminant(op) == std::mem::discriminant(&d.op)
                                    && is_subtype(&f.values[**v1].ty, &want)
                                    && check_implies(op, &d.op)))
                    })
                    .map(|(_, &v1)| v1)
                    .collect();
                hits.sort();
                // (Not this guard's own output, which a loop can bring
                // back to its block.)
                hits.into_iter().find_map(|v1| {
                    let db = def_block(f, v1, &inst_block);
                    (v1 != outp && db.is_some_and(|db| cfg.dominates(db, b)))
                        .then(|| (None, v1, f.values[v1].ty))
                })
            }
        };
        let Some((unbox, v, vt)) = known else {
            continue;
        };
        if !(is_subtype(&vt, &want)) {
            continue;
        }
        // Replace the guard with (an unbox and) a jump.
        f.blocks[b].insts.pop();
        let v = match (unbox, x) {
            (Some(op), Some(x)) => {
                let (_, rs) = f.add_inst(b, op, vec![x], &[vt], vec![]);
                rs[0]
            }
            _ => v,
        };
        // Another guard's stronger output (a layout with `types` for one
        // without) goes on as this guard's type: an op's rule need not be
        // monotone in its operands' (a `store_field` through a `types`
        // receiver demands a conforming value).
        let v = if !from_type && matches!(want, Type::Obj(_)) && f.values[v].ty != want {
            let (_, rs) = f.add_inst(b, Opcode::Weaken, vec![v], &[want], vec![]);
            rs[0]
        } else {
            v
        };
        let args = ok
            .args
            .iter()
            .map(|a| match a {
                EdgeArg::Out(0) => EdgeArg::Value(v),
                a => *a,
            })
            .collect();
        f.add_inst(
            b,
            Opcode::Jump,
            vec![],
            &[],
            vec![Edge {
                block: ok.block,
                args,
            }],
        );
        folded += 1;
    }
    folded
}

/// Replace each value `subst` maps by its image (to a fixpoint), and
/// drop the instructions whose results are all replaced. Returns how many
/// instructions it dropped.
pub(crate) fn replace_values(f: &mut Func, subst: &BTreeMap<Value, Value>) -> usize {
    if subst.is_empty() {
        return 0;
    }
    let resolve = |mut v: Value| {
        while let Some(&w) = subst.get(&v) {
            v = w;
        }
        v
    };
    let mut dropped = 0;
    for b in f.layout.clone() {
        let before = f.blocks[b].insts.len();
        let insts = std::mem::take(&mut f.blocks[b].insts);
        f.blocks[b].insts = insts
            .into_iter()
            .filter(|&i| f.insts[i].results.is_empty() || !f.insts[i].results.iter().all(|r| subst.contains_key(r)))
            .collect();
        dropped += before - f.blocks[b].insts.len();
        for &i in &f.blocks[b].insts.clone() {
            let d = &mut f.insts[i];
            for a in &mut d.args {
                *a = resolve(*a);
            }
            for e in &mut d.succs {
                for a in &mut e.args {
                    if let EdgeArg::Value(v) = a {
                        *v = resolve(*v);
                    }
                }
            }
        }
    }
    for l in &mut f.loops {
        if let Some(en) = l.entry.as_mut() {
            for v in &mut en.state {
                *v = resolve(*v);
            }
        }
    }
    for r in subst.keys() {
        f.values[*r].def = ValueDef::Unused;
    }
    dropped
}

/// Whether `sink_to_exits` runs.
const SINK_TO_EXITS: bool = true;

/// The actuals that an inlined callee reads (`arguments[k]`) are the operands
/// of its `inline.enter`: a read of one is that operand. Not a formal that the
/// frame may hold another value for. Returns how many it replaced.
pub fn forward_actuals(f: &mut Func) -> usize {
    let mut enter: BTreeMap<u32, Option<Inst>> = BTreeMap::new();
    let mut stored: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut reads = vec![];
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let fr = f.inst_frame[i];
            match f.insts[i].op {
                Opcode::InlineEnter => {
                    enter.entry(fr).and_modify(|e| *e = None).or_insert(Some(i));
                }
                Opcode::FrameStore(k) => {
                    stored.insert((fr, k));
                }
                Opcode::ActualArgOr(k) if fr != 0 => reads.push((i, fr, k)),
                _ => {}
            }
        }
    }
    let mut n = 0;
    for (i, fr, k) in reads {
        let Some(&Some(e)) = enter.get(&fr) else { continue };
        let fd = &f.inline_frames[fr as usize - 1];
        let (formals, argc) = (fd.shape.formals, fd.argc.unwrap_or(fd.shape.formals));
        // Slot 0 is `this`.
        if k < formals && stored.contains(&(fr, k + 1)) {
            continue;
        }
        let ty = f.values[f.insts[i].results[0]].ty;
        if k >= argc {
            if !is_subtype(&crate::mir::ops::const_val_type(ConstVal::Undefined), &ty) {
                continue;
            }
            f.insts[i].op = Opcode::ConstVal(ConstVal::Undefined);
        } else {
            let v = f.insts[e].args[2 + k as usize];
            let vt = f.values[v].ty;
            if !matches!(vt, Type::Val(_)) || !is_subtype(&vt, &ty) || !vt.killable_components().is_empty() {
                continue;
            }
            f.insts[i].op = Opcode::Weaken;
            f.insts[i].args = vec![v];
        }
        n += 1;
    }
    n
}

/// Removes each `restamp` of an object that `publish_layout` just stamped with
/// the same layout. Returns how many it removed.
pub fn fold_restamps(m: &Module, f: &mut Func) -> usize {
    let mut preds: BTreeMap<Block, Vec<Inst>> = BTreeMap::new();
    for &b in &f.layout {
        if let Some(t) = f.terminator(b) {
            for e in &f.insts[t].succs {
                preds.entry(e.block).or_default().push(t);
            }
        }
    }
    let mut gone = BTreeSet::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let Opcode::Restamp(r) = f.insts[i].op else { continue };
            let o = crate::mir::mem::root(f, f.insts[i].args[0], &preds);
            let ValueDef::Result(p, 0) = f.values[o].def else { continue };
            let key = f.values[o].ty.obj_info().and_then(|o| o.layout).map(|c| c.keys);
            if f.insts[p].op == Opcode::PublishLayout
                && key.is_some_and(|k| k.lo == k.hi && k.lo.get() == m.restamps[r as usize][0])
            {
                gone.insert(i);
            }
        }
    }
    if !gone.is_empty() {
        for b in f.layout.clone() {
            f.blocks[b].insts.retain(|i| !gone.contains(i));
        }
    }
    gone.len()
}

/// `inline.enter` takes its operands in any representation: a box made for it
/// is not needed.
fn unbox_enters(f: &mut Func) {
    for b in f.layout.clone() {
        for i in f.blocks[b].insts.clone() {
            if f.insts[i].op != Opcode::InlineEnter {
                continue;
            }
            for k in 1..f.insts[i].args.len() {
                let mut v = f.insts[i].args[k];
                while let ValueDef::Result(j, 0) = f.values[v].def {
                    match f.insts[j].op {
                        Opcode::Weaken => v = f.insts[j].args[0],
                        Opcode::Box | Opcode::BoxDouble => {
                            let x = f.insts[j].args[0];
                            if f.values[x].ty.killable_components().is_empty() {
                                f.insts[i].args[k] = x;
                            }
                            break;
                        }
                        _ => break,
                    }
                }
            }
        }
    }
}

/// Whether block `u` runs at most once for each time that `b`, which
/// dominates it, does: walking back from `u` reaches `b` without meeting `u`.
/// Gives up (false) after a few blocks.
fn at_most_once(preds: &BTreeMap<Block, Vec<Block>>, b: Block, u: Block) -> bool {
    let mut seen = BTreeSet::new();
    let mut work = vec![u];
    while let Some(x) = work.pop() {
        for &p in preds.get(&x).map(Vec::as_slice).unwrap_or(&[]) {
            if p == u || seen.len() > 32 {
                return false;
            }
            if p != b && seen.insert(p) {
                work.push(p);
            }
        }
    }
    true
}

/// §10.4: a value only exits use (a `box` of a value no fence can weaken,
/// the global object) is made on their paths, not on the hot one: a copy
/// at the head of each exit block that uses it, and none where it was. So is
/// one that a single other block uses, if that block runs no more often.
/// Its operands dominated the original, and so every exit block it
/// reached; a value with killable type components is left alone (its
/// live range would cross the fences the original's ended before).
pub fn sink_to_exits(f: &mut Func) -> usize {
    unbox_enters(f);
    let mut total = 0;
    // A sunk `weaken` leaves its operand to sink next.
    for _ in 0..3 {
        let n = sink_once(f);
        total += n;
        if n == 0 {
            break;
        }
    }
    total
}

fn sink_once(f: &mut Func) -> usize {
    let mut bpreds: BTreeMap<Block, Vec<Block>> = BTreeMap::new();
    for &b in &f.layout {
        for s in f.succs(b) {
            bpreds.entry(s).or_default().push(b);
        }
    }
    let is_exit = |f: &Func, b: Block| {
        f.terminator(b).is_some_and(|t| {
            matches!(f.insts[t].op, Opcode::Exit { .. } | Opcode::ExitThrow { .. } | Opcode::ExitInline { .. })
        })
    };
    // Every use, by block; a use on an edge disqualifies.
    let mut use_blocks: BTreeMap<Value, BTreeSet<Block>> = BTreeMap::new();
    let mut edge_used: BTreeSet<Value> = BTreeSet::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            for &a in &d.args {
                use_blocks.entry(a).or_default().insert(b);
            }
            for e in &d.succs {
                for a in &e.args {
                    if let EdgeArg::Value(v) = a {
                        edge_used.insert(*v);
                    }
                }
            }
        }
    }
    let mut sunk = 0;
    for b in f.layout.clone() {
        for i in f.blocks[b].insts.clone() {
            let d = f.insts[i].clone();
            let sinkable = match d.op {
                Opcode::GlobalObject | Opcode::GlobalLexicalEnv | Opcode::PrivateKey(_) => true,
                Opcode::Box | Opcode::BoxDouble | Opcode::Weaken => d
                    .args
                    .iter()
                    .all(|&a| !matches!(f.values[a].ty, Type::Raw(_)) && f.values[a].ty.killable_components().is_empty()),
                _ => false,
            };
            let [r] = d.results[..] else { continue };
            if !sinkable || edge_used.contains(&r) {
                continue;
            }
            let Some(ub) = use_blocks.get(&r) else { continue };
            if ub.contains(&b) {
                continue;
            }
            let mut other = ub.iter().filter(|&&u| !is_exit(f, u));
            if other.next().is_some_and(|&u| other.next().is_some() || !at_most_once(&bpreds, b, u)) {
                continue;
            }
            let ty = f.values[r].ty;
            for &u in ub.clone().iter() {
                let (j, rs) = f.add_inst(u, d.op, d.args.clone(), &[ty], vec![]);
                f.inst_frame[j] = f.inst_frame[i];
                let insts = &mut f.blocks[u].insts;
                insts.pop();
                insts.insert(0, j);
                for &k in &f.blocks[u].insts.clone() {
                    for a in f.insts[k].args.iter_mut() {
                        if *a == r {
                            *a = rs[0];
                        }
                    }
                }
                // The copy's operands are used here now.
                for &a in &d.args {
                    use_blocks.entry(a).or_default().insert(u);
                }
            }
            f.blocks[b].insts.retain(|&k| k != i);
            f.values[r].def = ValueDef::Unused;
            sunk += 1;
        }
    }
    sunk
}

/// Whether `gvn` runs.
const GVN: bool = true;

/// An op `gvn` may merge with an earlier one: pure, or reading only the
/// regions its effects name, with a result that is a function of its
/// operands (and, for the frame's environment, of the frame).
fn gvn_op(op: &Opcode) -> bool {
    matches!(
        op,
        Opcode::EnvCurrent
            | Opcode::GlobalObject
            | Opcode::GlobalLexicalEnv
            | Opcode::EnvCallee(_)
            | Opcode::EnvParent
            | Opcode::EnvLoad(_)
            | Opcode::LoadGName(_)
            | Opcode::LoadSlot(_)
            | Opcode::Unbox(_)
    )
}

/// Value numbering (MIR.md §3: facts are values, so CSE comes free) of
/// the ops `gvn_op` admits: an available-values forward dataflow over the
/// CFG, keyed by the op, its operands and (for an op reading its frame's
/// environment) its frame. An op kills the values whose reads its writes
/// overlap; an `inline.enter` kills its frame's environment (a re-entered
/// frame may hold another closure of the same script). Meet is
/// intersection. A may-GC op kills the managed values (keeping one across
/// it would root it, dearer than recomputing). A repeat whose earlier
/// value dominates it and has no
/// killable type component (so no fence can weaken it in between) is
/// removed, its uses renamed. Returns how many were removed.
pub fn gvn(m: &Module, f: &mut Func) -> usize {
    type Key = (Opcode, Vec<Value>, u32);
    let cfg = Cfg::new(f);
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    let key_of = |f: &Func, i: Inst| -> Option<Key> {
        let d = &f.insts[i];
        if !gvn_op(&d.op) || d.results.len() != 1 || !f.values[d.results[0]].ty.killable_components().is_empty() {
            return None;
        }
        let frame = if matches!(d.op, Opcode::EnvCurrent | Opcode::EnvCallee(_)) { f.inst_frame[i] } else { 0 };
        Some((d.op.clone(), d.args.clone(), frame))
    };
    // What a block leaves available, and the repeats in it given `avail`.
    let transfer = |f: &Func, b: Block, avail: &HashMap<Key, Value>| {
        let mut cur = avail.clone();
        let mut repeats: Vec<(Inst, Value)> = vec![];
        for &i in &f.blocks[b].insts {
            let d = &f.insts[i];
            if let Some(k) = key_of(f, i) {
                match cur.get(&k) {
                    Some(&v) => repeats.push((i, v)),
                    None => {
                        cur.insert(k, d.results[0]);
                    }
                }
                continue;
            }
            if d.op == Opcode::InlineEnter {
                let fr = f.inst_frame[i];
                cur.retain(|(op, _, frame), _| {
                    !(*frame == fr && matches!(op, Opcode::EnvCurrent | Opcode::EnvCallee(_)))
                });
            }
            let tys: Vec<Type> = d.args.iter().map(|&a| f.values[a].ty).collect();
            let fx = effects(&d.op, &tys, m);
            if fx.may_gc {
                // A managed value kept across a GC point is rooted (a
                // store, then a reload): dearer than recomputing it.
                cur.retain(|_, v| !f.values[*v].ty.may_hold_gc_thing());
            }
            if fx.writes.is_empty() {
                continue;
            }
            cur.retain(|(op, args, _), _| {
                let atys: Vec<Type> = args.iter().map(|&a| f.values[a].ty).collect();
                let reads = effects(op, &atys, m).reads;
                !reads.iter().any(|r| fx.writes.iter().any(|w| w.overlaps(r)))
            });
        }
        (cur, repeats)
    };
    let mut avail_in: BTreeMap<Block, Option<HashMap<Key, Value>>> = BTreeMap::new();
    for r in &f.roots {
        avail_in.insert(r.block, Some(HashMap::new()));
    }
    let mut changed = true;
    while changed {
        changed = false;
        for &b in &cfg.rpo {
            let Some(Some(inb)) = avail_in.get(&b).cloned() else {
                continue;
            };
            let (out, _) = transfer(f, b, &inb);
            let Some(t) = f.terminator(b) else { continue };
            for e in f.insts[t].succs.clone() {
                let s = e.block;
                let merged = match avail_in.get(&s).cloned().flatten() {
                    None if !f.roots.iter().any(|r| r.block == s) => out.clone(),
                    None => HashMap::new(),
                    Some(old) => old.into_iter().filter(|(k, v)| out.get(k) == Some(v)).collect(),
                };
                if avail_in.get(&s).cloned().flatten().as_ref() != Some(&merged) {
                    avail_in.insert(s, Some(merged));
                    changed = true;
                }
            }
        }
    }
    let mut subst: BTreeMap<Value, Value> = BTreeMap::new();
    let mut dead: BTreeSet<Inst> = BTreeSet::new();
    for &b in &cfg.rpo {
        let Some(Some(inb)) = avail_in.get(&b).cloned() else {
            continue;
        };
        let (_, repeats) = transfer(f, b, &inb);
        for (i, v) in repeats {
            let r = f.insts[i].results[0];
            let db = def_block(f, v, &inst_block);
            let dominates = db.is_some_and(|db| db == b || cfg.dominates(db, b));
            if dominates && (is_subtype(&f.values[v].ty, &f.values[r].ty) || f.values[v].ty == f.values[r].ty) {
                subst.insert(r, v);
                dead.insert(i);
            }
        }
    }
    if dead.is_empty() {
        return 0;
    }
    let resolve = |mut v: Value| {
        while let Some(&w) = subst.get(&v) {
            v = w;
        }
        v
    };
    for &b in &f.layout.clone() {
        f.blocks[b].insts.retain(|i| !dead.contains(i));
    }
    let insts: Vec<Inst> = f.layout.iter().flat_map(|&b| f.blocks[b].insts.clone()).collect();
    for i in insts {
        let d = &mut f.insts[i];
        for a in &mut d.args {
            *a = resolve(*a);
        }
        for e in &mut d.succs {
            for a in &mut e.args {
                if let EdgeArg::Value(v) = a {
                    *v = resolve(*v);
                }
            }
        }
    }
    for l in &mut f.loops {
        if let Some(e) = l.entry.as_mut() {
            for v in &mut e.state {
                *v = resolve(*v);
            }
        }
    }
    for r in subst.keys() {
        f.values[*r].def = ValueDef::Unused;
    }
    dead.len()
}

/// Whether loop-invariant ops are hoisted.
const LICM: bool = true;

/// Loop-invariant code motion (MIR.md §10.2, MIR-MEMORY.md §2, over
/// effects): a non-terminator in a loop that writes nothing, cannot GC,
/// throw or kill facts, reads only regions no instruction in the loop may
/// write (on an edge that stays in the loop), and whose operands are all
/// defined outside the loop (or hoisted), moves to the end of the loop's
/// preheader. Such an op is safe to run once before the loop even where
/// the loop would not have reached it (a `load_slot`'s receiver type
/// proves the slot; `Opcode::may_run_early`). Constants stay (nothing to
/// save). Returns how many moved.
pub fn licm(m: &Module, f: &mut Func) -> usize {
    let cfg = Cfg::new(f);
    let mut preds: BTreeMap<Block, Vec<Block>> = BTreeMap::new();
    for &b in &f.layout {
        for s in f.succs(b) {
            preds.entry(s).or_default().push(b);
        }
    }
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    let mut moved = 0;
    for l in f.loops.clone() {
        let (h, p) = (l.header, l.preheader);
        // The natural loop: back from the header's in-loop predecessors.
        let mut body: BTreeSet<Block> = BTreeSet::new();
        body.insert(h);
        let mut work: Vec<Block> = preds
            .get(&h)
            .map(|ps| ps.iter().copied().filter(|&q| cfg.dominates(h, q)).collect())
            .unwrap_or_default();
        // Unreachable blocks (a folded guard's former successor) are no
        // part of it.
        while let Some(b) = work.pop() {
            if body.insert(b) {
                work.extend(preds.get(&b).into_iter().flatten().copied().filter(|&q| cfg.reachable(q)));
            }
        }
        // An onramp into a loop nested in this one enters its body past
        // the preheader: then nothing can be hoisted there.
        if body.contains(&p) || f.terminator(p).is_none() || !body.iter().all(|&b| cfg.dominates(p, b)) {
            continue;
        }
        // What the loop may write, per edge: a dirty or err edge that
        // stays in the loop wrote whatever the engine ran.
        let mut writes = vec![];
        for &b in &body {
            for &i in &f.blocks[b].insts {
                let d = &f.insts[i];
                let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
                let fx = effects(&d.op, &tys, m);
                if d.succs.is_empty() {
                    writes.extend(crate::mir::mem::writes_on(f, m, i, &fx, None));
                }
                for (role, e) in f.succ_edges(i) {
                    if body.contains(&e.block) {
                        writes.extend(crate::mir::mem::writes_on(f, m, i, &fx, Some(role)));
                    }
                }
            }
        }
        let mut hoisted: BTreeSet<Value> = BTreeSet::new();
        let outside = |v: Value, hoisted: &BTreeSet<Value>| {
            hoisted.contains(&v)
                || match f.values[v].def {
                    ValueDef::Param(b, _) => !body.contains(&b),
                    ValueDef::Result(i, _) => inst_block.get(&i).is_some_and(|b| !body.contains(b)),
                    ValueDef::Unused => false,
                }
        };
        let frame = f.inst_frame[f.terminator(p).unwrap()];
        let mut picks: Vec<(Block, Inst)> = vec![];
        for &b in cfg.rpo.iter().filter(|b| body.contains(b)) {
            for &i in &f.blocks[b].insts {
                let d = &f.insts[i];
                if !d.succs.is_empty() || d.op.is_terminator() {
                    continue;
                }
                // Constants, and conversions that cost next to nothing
                // where they are and mostly feed exits and slow paths:
                // hoisted, they only lengthen live ranges across the loop.
                if matches!(
                    d.op,
                    Opcode::ConstVal(_)
                        | Opcode::ConstI32(_)
                        | Opcode::ConstF64(_)
                        | Opcode::ConstBool(_)
                        | Opcode::PrivateKey(_)
                        | Opcode::PrivateHas(..)
                        | Opcode::Box
                        | Opcode::BoxDouble
                        | Opcode::Weaken
                ) {
                    continue;
                }
                // An inlined callee's frame exists only once entered: its
                // frame-relative ops stay in it.
                if f.inst_frame[i] != frame {
                    continue;
                }
                let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
                let fx = effects(&d.op, &tys, m);
                let quiet = fx.writes.is_empty() && !fx.may_gc && !fx.may_throw && !fx.may_run_js && fx.kill.is_empty();
                if !quiet
                    || !d.op.may_run_early(&tys)
                    || fx.reads.iter().any(|r| writes.iter().any(|w| w.overlaps(r))) {
                    continue;
                }
                if !matches!(fx.flags, crate::mir::ops::FlagsEffect::Bits(b) if b == crate::mir::ops::FlagBits::NONE) {
                    continue;
                }
                if !d.args.iter().all(|&v| outside(v, &hoisted)) {
                    continue;
                }
                // A managed result live across the loop is rooted at each
                // of its GC points: a store and a reload there, against the
                // load hoisting saves on every iteration and the guards and
                // loads through it that can hoist after it
                // (MIR-MEMORY.md §2).
                hoisted.extend(d.results.iter().copied());
                picks.push((b, i));
            }
        }
        for (b, i) in picks {
            f.blocks[b].insts.retain(|&x| x != i);
            let pos = f.blocks[p].insts.len() - 1;
            f.blocks[p].insts.insert(pos, i);
            inst_block.insert(i, p);
            moved += 1;
        }
    }
    moved
}

/// Hoist guards out of loops (§10.2).
const HOIST_GUARDS: bool = true;

/// The guards `hoist_guards` moves: a check of an operand (or of global
/// state, for `check.fuse` and `check.binding`) whose fact only a kill
/// can end, and the numeric range checks (a pure function of their
/// operand: an invariant one passes or fails every iteration alike).
/// `guard.unbox.to_int32` continues in the loop if it fails, and would exit
/// every time in front of it.
fn hoistable_guard(op: &Opcode) -> bool {
    matches!(
        op,
        Opcode::GuardUnbox(
            UnboxKind::I32 | UnboxKind::F64Num | UnboxKind::Bool | UnboxKind::Obj | UnboxKind::Str
        ) | Opcode::GuardTags(_)
            | Opcode::GuardKind(_)
            | Opcode::GuardLayout { .. }
            | Opcode::GuardScript(_)
            | Opcode::CheckFuse(_)
            | Opcode::CheckBinding(..)
            | Opcode::CheckPrivate(..)
            | Opcode::IntToI32
            | Opcode::GuardRange(_)
            | Opcode::F64ToIntExact
    )
}

/// Guard hoisting (§10.2): a guard in a loop whose operand is defined
/// before the loop, whose fact nothing in the loop can kill, and which
/// runs on every iteration (its block dominates the loop's latches) moves
/// to the preheader, where its failure exits at the loop header with the
/// state the loop is entered with (the preheader's params, `LoopDecl`'s
/// `entry`). A `check.fuse` or `check.binding` also needs no JS to run in
/// the loop: a fuse blows, or the global's shape changes, without a kill
/// the types record. The guard in the loop becomes a jump carrying the
/// hoisted guard's outputs. Loops entered other than by their preheader
/// (an onramp into a nested loop, a generator's resume) are left alone.
/// Returns how many guards moved.
pub fn hoist_guards(m: &Module, f: &mut Func) -> usize {
    let cfg = Cfg::new(f);
    let mut preds: BTreeMap<Block, Vec<Block>> = BTreeMap::new();
    for &b in &f.layout {
        for s in f.succs(b) {
            preds.entry(s).or_default().push(b);
        }
    }
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    let mut moved = 0;
    for li in 0..f.loops.len() {
        let l = f.loops[li].clone();
        let Some(entry) = l.entry.clone() else { continue };
        let (h, p0) = (l.header, l.preheader);
        let Some(pt) = f.terminator(p0) else { continue };
        if f.insts[pt].op != Opcode::Jump || f.succs(p0) != vec![h] || f.inst_frame[pt] != 0 {
            continue;
        }
        let params = if entry.state.is_empty() {
            f.blocks[p0].params.clone()
        } else {
            entry.state.clone()
        };
        if entry.slots.iter().filter(|&&x| x).count() != params.len()
            || f.frame.exit_arity(entry.pc) != Some(entry.slots.len())
            || f.frame.live_elided_args(&entry.slots)
        {
            continue;
        }
        let mut body: BTreeSet<Block> = BTreeSet::new();
        body.insert(h);
        let latches: Vec<Block> = preds
            .get(&h)
            .map(|ps| ps.iter().copied().filter(|&q| cfg.dominates(h, q)).collect())
            .unwrap_or_default();
        let mut work = latches.clone();
        while let Some(b) = work.pop() {
            if body.insert(b) {
                work.extend(preds.get(&b).into_iter().flatten().copied().filter(|&q| cfg.reachable(q)));
            }
        }
        if latches.is_empty() || body.contains(&p0) || !body.iter().all(|&b| cfg.dominates(p0, b)) {
            continue;
        }
        // Candidates: guards of values from before the loop. Then, as a
        // greatest fixpoint, judge each on the loop as it would be with
        // every candidate hoisted (their in-loop copies jumps, so what
        // only their failures reach is gone): it must still run on every
        // iteration, and nothing left in the loop may kill its fact.
        let mut cands: Vec<(Inst, Vec<Type>)> = vec![];
        for &b in cfg.rpo.iter().filter(|b| body.contains(b)) {
            let Some(t) = f.terminator(b) else { continue };
            let d = &f.insts[t];
            if !hoistable_guard(&d.op) || d.succs.len() != 2 {
                continue;
            }
            if d.args.iter().any(|&a| def_block(f, a, &inst_block).is_none_or(|db| body.contains(&db))) {
                continue;
            }
            let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
            if !d.op.may_run_early(&tys) {
                continue;
            }
            let Ok(sig) = signature(&d.op, &tys, m) else { continue };
            cands.push((t, sig.outputs));
        }
        loop {
            let set: BTreeSet<Inst> = cands.iter().map(|(t, _)| *t).collect();
            // The loop's successors with the candidates' failures pruned.
            let succs = |b: Block| -> Vec<Block> {
                match f.terminator(b) {
                    Some(t) if set.contains(&t) => vec![f.insts[t].succs[0].block],
                    _ => f.succs(b),
                }
            };
            let reach = |skip: Option<Block>| -> BTreeSet<Block> {
                let mut seen = BTreeSet::new();
                let mut work = vec![h];
                while let Some(b) = work.pop() {
                    if Some(b) == skip || !body.contains(&b) || !seen.insert(b) {
                        continue;
                    }
                    work.extend(succs(b));
                }
                seen
            };
            let live = reach(None);
            let mut kills = vec![];
            let mut runs_js = false;
            for &b in &live {
                for &i in &f.blocks[b].insts {
                    let d = &f.insts[i];
                    let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
                    let fx = effects(&d.op, &tys, m);
                    // A kill on an edge that leaves the loop (an exit)
                    // ends nothing the loop goes on with.
                    if d.op.kill_site(&fx) == KillSite::Op {
                        kills.push(fx.kill);
                    }
                    kills.extend(
                        f.succ_edges(i)
                            .filter(|(_, e)| live.contains(&e.block))
                            .map(|(r, _)| d.op.kill_on(&fx, r))
                            .filter(|kill| !kill.is_empty()),
                    );
                    runs_js |= fx.may_run_js;
                }
            }
            let live_latches: Vec<Block> = latches.iter().copied().filter(|q| live.contains(q)).collect();
            let keep: Vec<(Inst, Vec<Type>)> = cands
                .iter()
                .filter(|(t, outs)| {
                    let b = inst_block[t];
                    let d = &f.insts[*t];
                    if !live.contains(&b) {
                        return false;
                    }
                    // Every iteration passes `b`: without it, no latch.
                    let without = reach(Some(b));
                    if live_latches.iter().any(|q| without.contains(q)) {
                        return false;
                    }
                    if matches!(d.op, Opcode::CheckFuse(_) | Opcode::CheckBinding(..)) && runs_js {
                        return false;
                    }
                    !outs.iter().any(|t| kills.iter().any(|k| k.matches(t)))
                })
                .cloned()
                .collect();
            if keep.len() == cands.len() {
                break;
            }
            cands = keep;
        }
        if cands.is_empty() {
            continue;
        }
        // One exit for the lot: the loop's entry state, at its header.
        let e = f.add_block();
        let (_, dead) = f.add_inst(e, Opcode::ConstVal(crate::mir::ops::ConstVal::Dead), vec![], &[Type::VAL_TOP], vec![]);
        let mut ps = params.iter();
        let ops: Vec<Value> = entry.slots.iter().map(|&x| if x { *ps.next().unwrap() } else { dead[0] }).collect();
        let exit = Opcode::Exit {
            pc: entry.pc,
            nargs: f.frame.formals,
            nlocals: f.frame.locals,
        };
        f.add_inst(e, exit, ops, &[], vec![]);
        for (t, outs) in cands {
            let d = f.insts[t].clone();
            let p = f.loops[li].preheader;
            let jt = f.terminator(p).unwrap();
            let jump = f.insts[jt].clone();
            f.blocks[p].insts.pop();
            let p2 = f.add_block();
            let hoisted: Vec<Value> = outs.iter().map(|&ty| f.add_param(p2, ty)).collect();
            let ok = Edge {
                block: p2,
                args: (0..outs.len()).map(|k| EdgeArg::Out(u32::try_from(k).unwrap())).collect(),
            };
            let (g, _) = f.add_inst(p, d.op, d.args.clone(), &[], vec![ok, Edge { block: e, args: vec![] }]);
            f.inst_frame[g] = 0;
            let (j, _) = f.add_inst(p2, Opcode::Jump, vec![], &[], jump.succs.clone());
            f.inst_frame[j] = 0;
            // The guard in the loop: now a jump with the hoisted outputs.
            let b = inst_block[&t];
            let okd = d.succs[0].clone();
            let args = okd
                .args
                .iter()
                .map(|a| match *a {
                    EdgeArg::Out(k) => EdgeArg::Value(hoisted[k as usize]),
                    ref a => a.clone(),
                })
                .collect();
            let frame = f.inst_frame[t];
            f.blocks[b].insts.pop();
            let (nj, _) = f.add_inst(b, Opcode::Jump, vec![], &[], vec![Edge { block: okd.block, args }]);
            f.inst_frame[nj] = frame;
            f.loops[li].preheader = p2;
            if let Some(e) = f.loops[li].entry.as_mut() {
                e.state = params.clone();
            }
            moved += 1;
        }
        // The CFG changed under the loops still to visit.
        return moved;
    }
    moved
}

/// Hoist read diamonds out of loops (MIR-MEMORY.md §2).
const HOIST_READS: bool = true;

/// Hoist a loop's invariant read *diamonds*: a single-entry region whose
/// entry is a guard (or `getprop.data`) on values from before the loop,
/// made only of guards, `getprop.data` and quiet reads of nothing the loop
/// writes, which rejoins at one block. The typed read of a predicted
/// layout with its by-name fallback (`guard.layout` -> `load_slot` |
/// `getprop.data` -> join) is one: no single op of it can move (the guard
/// does not exit, so `hoist_guards` leaves it), but the whole computes one
/// invariant value. The region moves to the preheader, its exits (a
/// `getprop.data` that would run code, a guard with an exiting failure)
/// become the loop's entry exit as `hoist_guards`' do, and the loop's
/// entry to it jumps to the join with the hoisted values. A failure there
/// is an exit the loop might not have taken (it may not have read the
/// field at all), which is sound: baseline runs the loop. Returns how many
/// regions moved; one loop per call, since the CFG changes.
pub fn hoist_reads(m: &Module, f: &mut Func) -> usize {
    let cfg = Cfg::new(f);
    let mut preds: BTreeMap<Block, Vec<Block>> = BTreeMap::new();
    for &b in &f.layout {
        for s in f.succs(b) {
            preds.entry(s).or_default().push(b);
        }
    }
    let mut inst_block = BTreeMap::new();
    for &b in &f.layout {
        for &i in &f.blocks[b].insts {
            inst_block.insert(i, b);
        }
    }
    let quiet = |fx: &Effects| {
        fx.writes.is_empty()
            && !fx.may_gc
            && !fx.may_throw
            && !fx.may_run_js
            && fx.kill.is_empty()
            && matches!(fx.flags, crate::mir::ops::FlagsEffect::Bits(b) if b == crate::mir::ops::FlagBits::NONE)
    };
    let private = crate::mir::verify::private_checks(f, &cfg.rpo);
    for li in 0..f.loops.len() {
        let l = f.loops[li].clone();
        let Some(entry) = l.entry.clone() else { continue };
        let (h, p0) = (l.header, l.preheader);
        let Some(pt) = f.terminator(p0) else { continue };
        if f.insts[pt].op != Opcode::Jump || f.succs(p0) != vec![h] || f.inst_frame[pt] != 0 {
            continue;
        }
        let params = if entry.state.is_empty() {
            f.blocks[p0].params.clone()
        } else {
            entry.state.clone()
        };
        if entry.slots.iter().filter(|&&x| x).count() != params.len()
            || f.frame.exit_arity(entry.pc) != Some(entry.slots.len())
            || f.frame.live_elided_args(&entry.slots)
        {
            continue;
        }
        let mut body: BTreeSet<Block> = BTreeSet::new();
        body.insert(h);
        let latches: Vec<Block> = preds
            .get(&h)
            .map(|ps| ps.iter().copied().filter(|&q| cfg.dominates(h, q)).collect())
            .unwrap_or_default();
        let mut work = latches.clone();
        while let Some(b) = work.pop() {
            if body.insert(b) {
                work.extend(preds.get(&b).into_iter().flatten().copied().filter(|&q| cfg.reachable(q)));
            }
        }
        if latches.is_empty() || body.contains(&p0) || !body.iter().all(|&b| cfg.dominates(p0, b)) {
            continue;
        }
        // What the loop writes and kills, on edges that stay in it.
        let mut writes = vec![];
        let mut kills = vec![];
        for &b in &body {
            for &i in &f.blocks[b].insts {
                let d = &f.insts[i];
                let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
                let fx = effects(&d.op, &tys, m);
                if d.succs.is_empty() {
                    writes.extend(crate::mir::mem::writes_on(f, m, i, &fx, None));
                }
                for (role, e) in f.succ_edges(i) {
                    if body.contains(&e.block) {
                        writes.extend(crate::mir::mem::writes_on(f, m, i, &fx, Some(role)));
                    }
                }
                if !fx.kill.is_empty() {
                    kills.push(fx.kill);
                }
            }
        }
        let outside = |v: Value| def_block(f, v, &inst_block).is_some_and(|b| !body.contains(&b));
        // A value from before the loop up to representation: a chain of
        // `box`/`weaken`/`unbox` in the loop (which `licm` leaves) over
        // one, or a constant, which moves with the region. The chain's
        // insts, defs first.
        let chain = |v: Value| -> Option<Vec<Inst>> {
            let mut out = vec![];
            let mut work = vec![(v, 0usize)];
            while let Some((v, depth)) = work.pop() {
                if outside(v) {
                    continue;
                }
                let ValueDef::Result(i, 0) = f.values[v].def else { return None };
                let d = &f.insts[i];
                if depth > 8
                    || f.inst_frame[i] != 0
                    || !matches!(
                        d.op,
                        Opcode::Box
                            | Opcode::Weaken
                            | Opcode::Unbox(_)
                            | Opcode::ConstBool(_)
                            | Opcode::ConstI32(_)
                            | Opcode::ConstF64(_)
                            | Opcode::ConstVal(_)
                    )
                {
                    return None;
                }
                if !out.contains(&i) {
                    out.push(i);
                }
                work.extend(d.args.iter().map(|&a| (a, depth + 1)));
            }
            out.reverse();
            Some(out)
        };
        // An exit block a region's failure may go to: outside the loop,
        // no params, ending in an exit.
        let exit_block = |b: Block| {
            !body.contains(&b)
                && f.blocks[b].params.is_empty()
                && f.terminator(b).is_some_and(|t| matches!(f.insts[t].op, Opcode::Exit { .. }))
        };
        // The ops a region may hold, with an operand rule checked later.
        let movable = |i: Inst| -> bool {
            let d = &f.insts[i];
            if f.inst_frame[i] != 0 {
                return false;
            }
            let tys: Vec<Type> = d.args.iter().map(|&v| f.values[v].ty).collect();
            match d.op {
                Opcode::Jump => {}
                // A read by a private name needs the check of its scope.
                Opcode::GetPropData(a) | Opcode::GetBaseData(a) => {
                    let checked = |leader| private.get(&p0).is_some_and(|c| c.contains(&leader));
                    if m.privates.get(&a).is_some_and(|p| !checked(p.leader)) {
                        return false;
                    }
                }
                ref op if hoistable_guard(op) && !matches!(op, Opcode::CheckFuse(_) | Opcode::CheckBinding(..)) => {}
                ref op if !op.is_terminator() => {
                    if matches!(op, Opcode::FrameStore(_)) {
                        return false;
                    }
                }
                _ => return false,
            }
            let fx = effects(&d.op, &tys, m);
            quiet(&fx)
                && d.op.may_run_early(&tys)
                && !fx.reads.iter().any(|r| writes.iter().any(|w| w.overlaps(r)))
        };
        for &e in cfg.rpo.iter().filter(|b| body.contains(b)) {
            let Some(t) = f.terminator(e) else { continue };
            let d = &f.insts[t];
            let starts = matches!(d.op, Opcode::GetPropData(_) | Opcode::GetBaseData(_))
                || hoistable_guard(&d.op) && !matches!(d.op, Opcode::CheckFuse(_) | Opcode::CheckBinding(..));
            if !starts || !movable(t) {
                continue;
            }
            // The operands and the values passed on the edges move with it.
            let edge_vals = d.succs.iter().flat_map(|s| s.args.iter()).filter_map(|a| match *a {
                EdgeArg::Value(v) => Some(v),
                _ => None,
            });
            let vals = d.args.iter().copied().chain(edge_vals);
            let Some(mut lift) = vals.map(chain).collect::<Option<Vec<_>>>().map(|c| c.concat()) else {
                continue;
            };
            // Every iteration passes it (as `hoist_guards` asks): a read
            // under a condition (`if (o) s += o.t`) may be one whose
            // receiver fails it on every entry.
            let mut seen = BTreeSet::new();
            let mut work = vec![h];
            while let Some(b) = work.pop() {
                if b == e || !body.contains(&b) || !seen.insert(b) {
                    continue;
                }
                work.extend(f.succs(b));
            }
            if latches.iter().any(|q| seen.contains(q)) {
                continue;
            }
            // The join: the nearest block every path from the entry back
            // to the header passes (paths into exits leave the loop). The
            // region: what the entry reaches before it.
            let reach_avoiding = |x: Option<Block>| -> (BTreeSet<Block>, bool) {
                let mut seen = BTreeSet::new();
                let mut back = false;
                let mut work: Vec<Block> = f.insts[t].succs.iter().map(|s| s.block).collect();
                while let Some(b) = work.pop() {
                    if Some(b) == x || !body.contains(&b) {
                        continue;
                    }
                    if b == h || b == e {
                        back = true;
                        continue;
                    }
                    if seen.insert(b) {
                        if seen.len() > 64 {
                            return (seen, true);
                        }
                        work.extend(f.succs(b));
                    }
                }
                (seen, back)
            };
            let (all, _) = reach_avoiding(None);
            let mut order: Vec<Block> = cfg.rpo.iter().copied().filter(|b| all.contains(b)).collect();
            order.truncate(16);
            let Some((join, region)) = order.into_iter().find_map(|x| {
                let (r, back) = reach_avoiding(Some(x));
                (!back).then_some((x, r))
            }) else {
                continue;
            };
            if !region.iter().all(|&b| f.blocks[b].insts.iter().all(|&i| movable(i))) {
                continue;
            }
            // Its edges go to itself, the join, or exits.
            let ok = std::iter::once(t).chain(region.iter().filter_map(|&b| f.terminator(b))).all(|i| {
                f.insts[i]
                    .succs
                    .iter()
                    .all(|s| region.contains(&s.block) || s.block == join || exit_block(s.block) && s.args.is_empty())
            });
            // Entered only from the entry and itself.
            let single = region.iter().all(|b| {
                preds
                    .get(b)
                    .into_iter()
                    .flatten()
                    .filter(|&&q| cfg.reachable(q))
                    .all(|q| *q == e || region.contains(q))
            });
            if !ok || !single || region.iter().any(|&b| f.terminator(b).is_none()) {
                continue;
            }
            // Its operands are from before the loop or its own; its
            // values reach the rest of the loop only as the join's params,
            // which no kill in the loop may end.
            let own = |v: Value| def_block(f, v, &inst_block).is_some_and(|b| region.contains(&b));
            let mut operands_ok = true;
            for &i in region.iter().flat_map(|&b| f.blocks[b].insts.iter()) {
                let d = &f.insts[i];
                let vals = d.args.iter().copied().chain(d.succs.iter().flat_map(|s| s.args.iter()).filter_map(|a| match *a {
                    EdgeArg::Value(v) => Some(v),
                    _ => None,
                }));
                for v in vals {
                    if own(v) {
                        continue;
                    }
                    match chain(v) {
                        Some(c) => lift.extend(c),
                        None => operands_ok = false,
                    }
                }
            }
            let mut seen_lift = BTreeSet::new();
            lift.retain(|&i| seen_lift.insert(i));
            // What the lifted chain defines lives across the loop where
            // the loop still uses it.
            let lifted_tys: Vec<Type> = lift.iter().flat_map(|&i| f.insts[i].results.iter().map(|&v| f.values[v].ty)).collect();
            let join_tys: Vec<Type> = f.blocks[join].params.iter().map(|&v| f.values[v].ty).collect();
            if !operands_ok || join_tys.iter().chain(&lifted_tys).any(|ty| kills.iter().any(|k| k.matches(ty))) {
                continue;
            }
            // Move it: the entry's op ends the preheader, the region's
            // edges to the join go to a new preheader with its params, and
            // its exits are the loop's entry exit.
            let ex = f.add_block();
            let (_, dead) = f.add_inst(ex, Opcode::ConstVal(crate::mir::ops::ConstVal::Dead), vec![], &[Type::VAL_TOP], vec![]);
            let mut ps = params.iter();
            let ops: Vec<Value> = entry.slots.iter().map(|&x| if x { *ps.next().unwrap() } else { dead[0] }).collect();
            let exit = Opcode::Exit {
                pc: entry.pc,
                nargs: f.frame.formals,
                nlocals: f.frame.locals,
            };
            f.add_inst(ex, exit, ops, &[], vec![]);
            let p2 = f.add_block();
            let hoisted: Vec<Value> = join_tys.iter().map(|&ty| f.add_param(p2, ty)).collect();
            let jump = f.insts[pt].clone();
            f.blocks[p0].insts.pop();
            let (nj, _) = f.add_inst(p2, Opcode::Jump, vec![], &[], jump.succs.clone());
            f.inst_frame[nj] = 0;
            let retarget = |f: &mut Func, i: Inst| {
                for s in f.insts[i].succs.iter_mut() {
                    if s.block == join {
                        s.block = p2;
                    } else if !region.contains(&s.block) && s.args.is_empty() && !body.contains(&s.block) {
                        s.block = ex;
                    }
                }
            };
            for &b in &region {
                let rt = f.terminator(b).unwrap();
                retarget(f, rt);
            }
            for &i in &lift {
                let b = inst_block[&i];
                f.blocks[b].insts.retain(|&x| x != i);
                f.blocks[p0].insts.push(i);
            }
            let td = f.insts[t].clone();
            f.blocks[e].insts.pop();
            let (moved, _) = f.add_inst(p0, td.op, td.args.clone(), &[], td.succs.clone());
            f.inst_frame[moved] = 0;
            retarget(f, moved);
            let frame = f.inst_frame[t];
            let args = hoisted.iter().map(|&v| EdgeArg::Value(v)).collect();
            let (ej, _) = f.add_inst(e, Opcode::Jump, vec![], &[], vec![Edge { block: join, args }]);
            f.inst_frame[ej] = frame;
            f.loops[li].preheader = p2;
            if let Some(en) = f.loops[li].entry.as_mut() {
                en.state = params.clone();
            }
            return 1;
        }
    }
    0
}

/// Whether `narrow_ints` and `onramp_ranges` run.
const INT_RANGES: bool = true;

/// How many times a value's range may grow before it widens to its
/// declared type (a loop-carried count, `i + 1`, grows every round).
const RANGE_WIDEN_AFTER: u32 = 3;

/// The ops whose int32 result or output `int_ranges` recomputes from its
/// operands' ranges.
fn ranged_op(op: &Opcode) -> bool {
    matches!(op, Opcode::I32Ovf(_) | Opcode::I32Wrap(_) | Opcode::I32Bit(_) | Opcode::ConstI32(_) | Opcode::GuardRange(_))
}

/// The int32 ranges of a function's values, from the ops' rules and, for
/// block params, the hull of what their edges pass (§10.6): an optimistic
/// fixpoint in reverse postorder, where an edge not reached yet passes
/// nothing and a value whose range keeps growing widens to its declared
/// type. Edges from `skip` blocks do not count. Values with no entry keep
/// their declared type.
fn int_ranges(m: &Module, f: &Func, skip: &BTreeSet<Block>) -> HashMap<Value, IRange> {
    let cfg = Cfg::new(f);
    let mut cur: HashMap<Value, IRange> = HashMap::new();
    let mut grown: HashMap<Value, u32> = HashMap::new();
    let declared = |v: Value| match f.values[v].ty {
        Type::I32(r) => Some(r),
        _ => None,
    };
    let range_of = |cur: &HashMap<Value, IRange>, v: Value| -> Option<IRange> {
        match f.values[v].def {
            ValueDef::Param(..) => cur.get(&v).copied(),
            ValueDef::Result(i, _) if ranged_op(&f.insts[i].op) => cur.get(&v).copied(),
            _ => declared(v),
        }
    };
    let mut changed = true;
    while changed {
        changed = false;
        let mut set = |cur: &mut HashMap<Value, IRange>, v: Value, r: IRange| {
            let Some(d) = declared(v) else { return };
            let r = IRange::new(r.lo.max(d.lo), r.hi.min(d.hi));
            let next = match cur.get(&v) {
                None => r,
                Some(old) if old.contains(&r) => return,
                Some(old) => {
                    let n = grown.entry(v).or_insert(0);
                    *n += 1;
                    if *n > RANGE_WIDEN_AFTER {
                        d
                    } else {
                        old.hull(&r)
                    }
                }
            };
            if cur.get(&v) != Some(&next) {
                cur.insert(v, next);
                changed = true;
            }
        };
        for &b in &cfg.rpo {
            for &i in &f.blocks[b].insts {
                let d = &f.insts[i];
                let arg_tys = |cur: &HashMap<Value, IRange>| -> Option<Vec<Type>> {
                    d.args
                        .iter()
                        .map(|&a| match f.values[a].ty {
                            Type::I32(_) => range_of(cur, a).map(Type::I32),
                            t => Some(t),
                        })
                        .collect()
                };
                let sig = if ranged_op(&d.op) {
                    arg_tys(&cur).and_then(|t| signature(&d.op, &t, m).ok())
                } else {
                    None
                };
                if let Some(s) = &sig {
                    for (&r, t) in d.results.iter().zip(&s.results) {
                        if let Type::I32(x) = t {
                            set(&mut cur, r, *x);
                        }
                    }
                }
                if skip.contains(&b) {
                    continue;
                }
                for e in &d.succs {
                    for (k, a) in e.args.iter().enumerate() {
                        let p = f.blocks[e.block].params[k];
                        let Some(pd) = declared(p) else { continue };
                        let r = match *a {
                            EdgeArg::Value(v) => match f.values[v].ty {
                                Type::I32(_) => range_of(&cur, v),
                                _ => Some(pd),
                            },
                            EdgeArg::Out(o) => match &sig {
                                Some(s) => match s.outputs.get(o as usize) {
                                    Some(Type::I32(x)) => Some(*x),
                                    _ => Some(pd),
                                },
                                // Not ranged: the op's own output type.
                                None => Some(pd),
                            },
                        };
                        if let Some(r) = r {
                            set(&mut cur, p, r);
                        }
                    }
                }
            }
        }
    }
    cur
}

/// Narrow int32 values to the ranges `int_ranges` finds (block params
/// especially, whose declared type is the builder's `i32`). Returns how
/// many types it narrowed.
pub fn narrow_ints(m: &Module, f: &mut Func) -> usize {
    let r = int_ranges(m, f, &BTreeSet::new());
    let mut n = 0;
    for (v, x) in r {
        if let Type::I32(d) = f.values[v].ty {
            if d.contains(&x) && d != x {
                f.values[v].ty = Type::I32(x);
                n += 1;
            }
        }
    }
    n
}

/// An onramp's values come from the baseline frame, so a loop param an
/// onramp feeds has no range however narrow the loop's entry path makes
/// it. Where the param's other edges prove a range the onramp's value
/// lacks, the onramp guards its value into that range (exiting at the
/// loop header, as its other guards do), so the param keeps it. The
/// ranges hold of the program, not of a speculation, so the guard never
/// fails in practice. Returns how many guards it added.
pub fn onramp_ranges(m: &Module, f: &mut Func) -> usize {
    let preheaders: BTreeSet<Block> = f.loops.iter().map(|l| l.preheader).collect();
    // Each onramp's chain (its blocks until the preheader), its jump into
    // the preheader, and its exit block.
    let mut chains: Vec<(BTreeSet<Block>, Inst, Block, Block)> = vec![];
    for r in f.roots.clone() {
        if !matches!(r.kind, RootKind::Onramp(_)) {
            continue;
        }
        let mut blocks = BTreeSet::new();
        let (mut b, mut exit) = (r.block, None);
        let jump = loop {
            blocks.insert(b);
            let Some(t) = f.terminator(b) else { break None };
            let d = &f.insts[t];
            if d.op == Opcode::Jump {
                break preheaders.contains(&d.succs[0].block).then_some(t);
            }
            if !is_guard(&d.op) || d.succs.len() != 2 {
                break None;
            }
            let fb = d.succs[1].block;
            if f.terminator(fb).is_some_and(|x| f.insts[x].op.exit_shape().is_some()) && f.blocks[fb].params.is_empty() {
                exit = Some(fb);
            }
            b = d.succs[0].block;
        };
        if let (Some(j), Some(x)) = (jump, exit) {
            chains.push((blocks, j, b, x));
        }
    }
    if chains.is_empty() {
        return 0;
    }
    let skip: BTreeSet<Block> = chains.iter().flat_map(|c| c.0.iter().copied()).collect();
    let others = int_ranges(m, f, &skip);
    let mut added = 0;
    for (_, j, b, exit) in chains {
        let pre = f.insts[j].succs[0].block;
        let mut args = f.insts[j].succs[0].args.clone();
        // The onramp enters mid-loop: a value must be in the range of the
        // header param its preheader param becomes (the loop-carried hull,
        // back edges included), not in the entry path's own range.
        let Some(pt) = f.terminator(pre) else { continue };
        let pd = &f.insts[pt];
        if pd.op != Opcode::Jump {
            continue;
        }
        let header = pd.succs[0].block;
        let mut want: Vec<(usize, Value, IRange)> = vec![];
        for (k, a) in args.iter().enumerate() {
            let EdgeArg::Value(v) = *a else { continue };
            let p = f.blocks[pre].params[k];
            let into: Vec<Value> = pd.succs[0]
                .args
                .iter()
                .zip(&f.blocks[header].params)
                .filter(|(x, _)| **x == EdgeArg::Value(p))
                .map(|(_, &h)| h)
                .collect();
            let need = match into.as_slice() {
                // Not carried by the header: the entry range is all there is.
                [] => others.get(&p).copied(),
                [h] => others.get(h).copied(),
                _ => None,
            };
            let (Type::I32(have), Some(need)) = (f.values[v].ty, need) else { continue };
            if have.contains(&need) && have != need {
                want.push((k, v, need));
            }
        }
        if want.is_empty() {
            continue;
        }
        let frame = f.inst_frame[j];
        // Replace the jump by a chain of guards ending in it.
        let popped = f.blocks[b].insts.pop();
        debug_assert_eq!(popped, Some(j));
        let mut at = b;
        for (k, v, need) in want {
            let nb = f.add_block();
            let out = f.add_param(nb, Type::I32(need));
            let (g, _) = f.add_inst(
                at,
                Opcode::GuardRange(need),
                vec![v],
                &[],
                vec![
                    Edge { block: nb, args: vec![EdgeArg::Out(0)] },
                    Edge { block: exit, args: vec![] },
                ],
            );
            f.inst_frame[g] = frame;
            args[k] = EdgeArg::Value(out);
            at = nb;
            added += 1;
        }
        let (nj, _) = f.add_inst(at, Opcode::Jump, vec![], &[], vec![Edge { block: pre, args }]);
        f.inst_frame[nj] = frame;
    }
    added
}
