//! Simplifies a function body before it is encoded:
//!
//! - Equal pure values are computed once.
//! - Operations on constants are folded, and branches whose condition is
//!   constant or known from a dominating branch become unconditional.
//! - Block parameters that get the same value from all predecessors are
//!   removed. waffle keeps each parameter in a local, which every branch to the
//!   block sets.
//! - Unused values are removed, and unused loads that can't trap.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};
use waffle::cfg::CFGInfo;
use waffle::entity::EntityRef;
use waffle::{Block, BlockTarget, FunctionBody, Operator, SideEffect, Terminator, Type, Value, ValueDef};

/// Simplify `body`. The `patched` constants don't have their final value yet.
pub fn simplify(body: &mut FunctionBody, patched: &[Value]) {
    if !body.blocks[body.entry].preds.is_empty() {
        return;
    }
    let mut opaque = vec![false; body.values.len()];
    for &v in patched {
        opaque[v.index()] = true;
    }
    remove_same_params(body, &opaque);
    let numbered = number_values(body, &opaque);
    if numbered.branches_removed {
        clear_unreachable(body);
        remove_same_params(body, &opaque);
    }
    remove_unused(body, &numbered.safe_loads);
    repeat_small_ops(body);
    body.recompute_edges();
}

fn targets(t: &Terminator) -> Vec<&BlockTarget> {
    match t {
        Terminator::Br { target } => vec![target],
        Terminator::CondBr { if_true, if_false, .. } => vec![if_true, if_false],
        Terminator::Select { targets, default, .. } => targets.iter().chain([default]).collect(),
        Terminator::Return { .. } | Terminator::Unreachable | Terminator::None => vec![],
    }
}

/// A constant, by its type and bits.
type Const = (Type, u64);

fn constant(body: &FunctionBody, opaque: &[bool], v: Value) -> Option<Const> {
    match body.values[v] {
        _ if opaque.get(v.index()) == Some(&true) => None,
        ValueDef::Operator(Operator::I32Const { value }, ..) => Some((Type::I32, value.into())),
        ValueDef::Operator(Operator::I64Const { value }, ..) => Some((Type::I64, value)),
        ValueDef::Operator(Operator::F64Const { value }, ..) => Some((Type::F64, value)),
        _ => None,
    }
}

fn const_op((ty, bits): Const) -> Operator {
    match ty {
        Type::I32 => Operator::I32Const { value: bits as u32 },
        Type::I64 => Operator::I64Const { value: bits },
        _ => Operator::F64Const { value: bits },
    }
}

/// The branch arguments of all parameters but the entry's, which have the
/// numbers `0..`.
struct Params {
    /// The number of each block's first parameter.
    first: Vec<u32>,
    values: Vec<Value>,
    number: HashMap<Value, u32>,
    args: Vec<Vec<Value>>,
}

impl Params {
    fn new(body: &FunctionBody) -> Params {
        let mut p = Params { first: vec![0; body.blocks.len()], values: vec![], number: HashMap::default(), args: vec![] };
        for (b, block) in body.blocks.entries().filter(|&(b, _)| b != body.entry) {
            p.first[b.index()] = p.values.len() as u32;
            for &(_, v) in &block.params {
                p.number.insert(v, p.values.len() as u32);
                p.values.push(v);
            }
        }
        p.args = vec![vec![]; p.values.len()];
        for (_, block) in body.blocks.entries() {
            for t in targets(&block.terminator) {
                for (i, &arg) in t.args.iter().enumerate() {
                    p.args[p.first[t.block.index()] as usize + i].push(body.resolve_alias(arg));
                }
            }
        }
        p
    }

    /// Remove the parameters for which `kept` is false, and their arguments.
    fn retain(&self, body: &mut FunctionBody, kept: &[bool]) {
        let entry = body.entry;
        for b in body.blocks.iter().collect::<Vec<_>>() {
            if b != entry {
                let mut n = self.first[b.index()] as usize;
                body.blocks[b].params.retain(|_| {
                    n += 1;
                    kept[n - 1]
                });
                for (i, (ty, v)) in body.blocks[b].params.clone().into_iter().enumerate() {
                    body.values[v] = ValueDef::BlockParam(b, i as u32, ty);
                }
            }
            body.blocks[b].terminator.update_targets(|t| {
                let mut n = self.first[t.block.index()] as usize;
                t.args.retain(|_| {
                    n += 1;
                    kept[n - 1]
                });
            });
        }
    }
}

/// What a parameter gets from a branch.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Const(Const),
    Value(Value),
}

/// Replace the parameters that get only themselves and one other value.
fn remove_same_params(body: &mut FunctionBody, opaque: &[bool]) {
    let p = Params::new(body);
    if p.values.is_empty() {
        return;
    }
    let mut users: Vec<Vec<u32>> = vec![vec![]; p.values.len()];
    for (i, args) in p.args.iter().enumerate() {
        for n in args.iter().filter_map(|a| p.number.get(a)) {
            users[*n as usize].push(i as u32);
        }
    }
    let mut same: Vec<Option<Source>> = vec![None; p.values.len()];
    let source = |body: &FunctionBody, same: &[Option<Source>], mut v: Value| loop {
        match p.number.get(&v).and_then(|&n| same[n as usize]) {
            Some(Source::Value(to)) => v = to,
            Some(constant) => return constant,
            None => return constant(body, opaque, v).map_or(Source::Value(v), Source::Const),
        }
    };
    let mut work: Vec<u32> = (0..p.values.len() as u32).rev().collect();
    while let Some(n) = work.pop() {
        let i = n as usize;
        if same[i].is_some() {
            continue;
        }
        let mut only = None;
        let one = p.args[i].iter().all(|&a| {
            let s = source(body, &same, a);
            s == Source::Value(p.values[i]) || *only.get_or_insert(s) == s
        });
        if one && only.is_some() {
            same[i] = only;
            work.extend(&users[i]);
        }
    }
    let mut constants: HashMap<Const, Value> = HashMap::default();
    for i in 0..p.values.len() {
        if same[i].is_none() {
            continue;
        }
        let to = match source(body, &same, p.values[i]) {
            Source::Value(v) => v,
            Source::Const(c) => {
                *constants.entry(c).or_insert_with(|| body.add_op(body.entry, const_op(c), &[], &[c.0]))
            }
        };
        body.values[p.values[i]] = ValueDef::Alias(to);
    }
    let kept: Vec<bool> = same.iter().map(|s| s.is_none()).collect();
    p.retain(body, &kept);
}

/// A map whose changes in a part of the dominator tree are undone after it.
struct Scoped<K, V> {
    map: HashMap<K, V>,
    undo: Vec<(K, Option<V>)>,
}

impl<K: Clone + Eq + std::hash::Hash, V: Copy> Scoped<K, V> {
    fn new() -> Self {
        Scoped { map: HashMap::default(), undo: vec![] }
    }

    fn insert(&mut self, k: K, v: V) {
        let old = self.map.insert(k.clone(), v);
        self.undo.push((k, old));
    }

    fn undo_to(&mut self, len: usize) {
        for (k, old) in self.undo.drain(len..).rev() {
            match old {
                Some(v) => self.map.insert(k, v),
                None => self.map.remove(&k),
            };
        }
    }
}

type Key = (Operator, Vec<Value>);

struct Numbering<'a> {
    opaque: &'a [bool],
    computed: Scoped<Key, Value>,
    /// Values that branches prove to be constant.
    known: Scoped<Value, u64>,
    /// The end of the memory, relative to an address, that loads and stores have
    /// accessed.
    accessed: Scoped<Value, u64>,
    result: Numbered,
}

#[derive(Default)]
struct Numbered {
    branches_removed: bool,
    /// Loads that can't trap.
    safe_loads: HashSet<Value>,
}

/// Reuse, fold and resolve.
fn number_values(body: &mut FunctionBody, opaque: &[bool]) -> Numbered {
    let cfg = CFGInfo::new(body);
    let mut n = Numbering {
        opaque,
        computed: Scoped::new(),
        known: Scoped::new(),
        accessed: Scoped::new(),
        result: Numbered::default(),
    };
    // Blocks to enter, with the condition that is true or false in them, and
    // the state to go back to when a block and those it dominates are done.
    enum Step {
        Enter(Block),
        Leave(usize, usize, usize),
    }
    let mut learned: HashMap<Block, (Value, bool)> = HashMap::default();
    let mut work = vec![Step::Enter(body.entry)];
    while let Some(step) = work.pop() {
        let b = match step {
            Step::Enter(b) => b,
            Step::Leave(computed, known, accessed) => {
                n.computed.undo_to(computed);
                n.known.undo_to(known);
                n.accessed.undo_to(accessed);
                continue;
            }
        };
        work.push(Step::Leave(n.computed.undo.len(), n.known.undo.len(), n.accessed.undo.len()));
        if let Some(&(cond, truth)) = learned.get(&b) {
            n.learn(body, cond, truth, 0);
        }
        let mut insts = std::mem::take(&mut body.blocks[b].insts);
        insts.retain(|&v| n.visit(body, v));
        body.blocks[b].insts = insts;

        let mut terminator = std::mem::take(&mut body.blocks[b].terminator);
        let only = match &terminator {
            Terminator::CondBr { cond, if_true, if_false } => {
                let cond = body.resolve_alias(*cond);
                for (t, truth) in [(if_true, true), (if_false, false)] {
                    if cfg.preds[t.block].len() == 1 {
                        learned.insert(t.block, (cond, truth));
                    }
                }
                match n.constant(body, cond) {
                    Some((_, c)) => Some(if c != 0 { if_true.clone() } else { if_false.clone() }),
                    None => None,
                }
            }
            Terminator::Select { value, targets, default } => {
                let value = body.resolve_alias(*value);
                n.constant(body, value).map(|(_, c)| targets.get(c as usize).unwrap_or(default).clone())
            }
            _ => None,
        };
        if let Some(target) = only {
            terminator = Terminator::Br { target };
            n.result.branches_removed = true;
        }
        body.blocks[b].terminator = terminator;
        work.extend(cfg.dom_children(b).map(Step::Enter));
    }
    n.result
}

impl Numbering<'_> {
    fn constant(&self, body: &FunctionBody, v: Value) -> Option<Const> {
        constant(body, self.opaque, v).or_else(|| Some((body.values[v].ty(&body.type_pool)?, *self.known.map.get(&v)?)))
    }

    /// Record what follows from a condition that is true or false.
    fn learn(&mut self, body: &FunctionBody, cond: Value, truth: bool, depth: u32) {
        let ValueDef::Operator(op, args, _) = body.values[cond] else {
            if !truth {
                self.known.insert(cond, 0);
            }
            return;
        };
        if !truth || is_bool(&op) {
            self.known.insert(cond, truth.into());
        }
        let args: Vec<Value> = body.arg_pool[args].iter().map(|&a| body.resolve_alias(a)).collect();
        match (op, &args[..]) {
            (Operator::I32Eqz, &[x]) => self.learn(body, x, !truth, depth),
            (Operator::I64Eqz, &[x]) if truth => self.known.insert(x, 0),
            (Operator::I32Eq | Operator::I64Eq, &[x, y]) if truth => self.equal(body, x, y),
            (Operator::I32Ne | Operator::I64Ne, &[x, y]) if !truth => self.equal(body, x, y),
            (Operator::I32And, &[x, y]) if truth && depth < MAX_DEPTH => {
                self.learn(body, x, true, depth + 1);
                self.learn(body, y, true, depth + 1);
            }
            (Operator::I32Or, &[x, y]) if !truth && depth < MAX_DEPTH => {
                self.learn(body, x, false, depth + 1);
                self.learn(body, y, false, depth + 1);
            }
            _ => {}
        }
    }

    fn equal(&mut self, body: &FunctionBody, x: Value, y: Value) {
        for (x, y) in [(x, y), (y, x)] {
            if let (None, Some((_, c))) = (self.constant(body, x), self.constant(body, y)) {
                self.known.insert(x, c);
            }
        }
    }

    /// Simplify the instruction `v`. Returns false if it is no longer needed.
    fn visit(&mut self, body: &mut FunctionBody, v: Value) -> bool {
        let (op, args, ty) = match &mut body.values[v] {
            &mut ValueDef::Operator(op, args, tys) => (op, args, tys),
            _ => return true,
        };
        for i in 0..args.len() {
            let a = body.arg_pool[args][i];
            body.arg_pool[args][i] = body.resolve_alias(a);
        }
        if let Some(end) = access_end(&op) {
            let base = body.arg_pool[args][0];
            let before = self.accessed.map.get(&base).copied().unwrap_or(0);
            // The compiler only patches in addresses of its own data.
            if op.effects().contains(&SideEffect::ReadMem) && (end <= before || self.opaque.get(base.index()) == Some(&true)) {
                self.result.safe_loads.insert(v);
            }
            if end > before {
                self.accessed.insert(base, end);
            }
        }
        if self.opaque.get(v.index()) == Some(&true) || !op.is_pure() || ty.len() != 1 {
            return true;
        }
        let mut args: Vec<Value> = body.arg_pool[args].to_vec();
        let consts: Vec<Option<Const>> = args.iter().map(|&a| self.constant(body, a)).collect();
        let bits: Option<Vec<u64>> = consts.iter().map(|c| c.map(|c| c.1)).collect();
        let is_const = args.is_empty();
        let mut op = op;
        if let (false, Some(c)) = (is_const, bits.and_then(|bits| fold(&op, &bits))) {
            op = const_op(c);
            args.clear();
            body.values[v] = ValueDef::Operator(op, Default::default(), body.single_type_list(c.0));
        } else if let Some(same) = self.identity(body, &op, &args, &consts) {
            body.values[v] = ValueDef::Alias(same);
            return false;
        }
        if is_commutative(&op) && args[0].index() > args[1].index() {
            args.swap(0, 1);
        }
        let key = (op, args);
        if let Some(&same) = self.computed.map.get(&key) {
            body.values[v] = ValueDef::Alias(same);
            return false;
        }
        self.computed.insert(key, v);
        true
    }

    /// The argument that the result of `op` is equal to, if any.
    fn identity(&self, body: &FunctionBody, op: &Operator, args: &[Value], consts: &[Option<Const>]) -> Option<Value> {
        use Operator::*;
        let bits: Vec<Option<u64>> = consts.iter().map(|c| c.map(|c| c.1)).collect();
        let bool = |v: Value| matches!(&body.values[v], ValueDef::Operator(op, ..) if is_bool(op));
        match (op, args, &bits[..]) {
            (Select | TypedSelect { .. }, &[x, y, _], &[_, _, Some(c)]) => Some(if c != 0 { x } else { y }),
            (Select | TypedSelect { .. }, &[x, y, _], _) if x == y => Some(x),
            (I32Or | I32Xor | I32Add | I64Or | I64Xor | I64Add, &[x, _], &[_, Some(0)]) => Some(x),
            (I32Or | I32Xor | I32Add | I64Or | I64Xor | I64Add, &[_, x], &[Some(0), _]) => Some(x),
            (I32Sub | I32Shl | I32ShrS | I32ShrU | I64Sub | I64Shl | I64ShrS | I64ShrU, &[x, _], &[_, Some(0)]) => Some(x),
            (I32And, &[x, _], &[_, Some(1)]) | (I32And, &[_, x], &[Some(1), _]) if bool(x) => Some(x),
            (I32And | I32Or | I64And | I64Or, &[x, y], _) if x == y => Some(x),
            _ => None,
        }
    }
}

/// How many `and`s and `or`s inside each other to look into.
const MAX_DEPTH: u32 = 4;

/// The end of the memory that a load or store accesses, relative to its address
/// operand.
fn access_end(op: &Operator) -> Option<u64> {
    use Operator::*;
    let (memory, size) = match op {
        I32Load { memory } | F32Load { memory } | I32Store { memory } | F32Store { memory } => (memory, 4),
        I64Load { memory } | F64Load { memory } | I64Store { memory } | F64Store { memory } => (memory, 8),
        I64Load32S { memory } | I64Load32U { memory } | I64Store32 { memory } => (memory, 4),
        I32Load16S { memory } | I32Load16U { memory } | I32Store16 { memory } => (memory, 2),
        I32Load8S { memory } | I32Load8U { memory } | I32Store8 { memory } => (memory, 1),
        _ => return None,
    };
    Some(u64::from(memory.offset) + size)
}

/// Whether the result is 0 or 1.
fn is_bool(op: &Operator) -> bool {
    use Operator::*;
    matches!(
        op,
        I32Eqz | I32Eq | I32Ne | I32LtS | I32LtU | I32GtS | I32GtU | I32LeS | I32LeU | I32GeS | I32GeU | I64Eqz | I64Eq
            | I64Ne | I64LtS | I64LtU | I64GtS | I64GtU | I64LeS | I64LeU | I64GeS | I64GeU | F64Eq | F64Ne | F64Lt | F64Gt
            | F64Le | F64Ge
    )
}

fn is_commutative(op: &Operator) -> bool {
    use Operator::*;
    matches!(op, I32Eq | I32Ne | I32Add | I32Mul | I32And | I32Or | I32Xor | I64Eq | I64Ne | I64Add | I64Mul | I64And | I64Or | I64Xor)
}

/// Compute `op` for constant arguments, of which the `i32`s are zero-extended.
fn fold(op: &Operator, args: &[u64]) -> Option<Const> {
    use Operator::*;
    let int = |v: u32| Some((Type::I32, u64::from(v)));
    let bool = |v: bool| Some((Type::I32, u64::from(v)));
    let long = |v: u64| Some((Type::I64, v));
    match (op, args) {
        (I32Eqz | I64Eqz, &[x]) => return bool(x == 0),
        (I32WrapI64, &[x]) => return int(x as u32),
        (I64ExtendI32U, &[x]) => return long(x),
        (I64ExtendI32S, &[x]) => return long(x as i32 as i64 as u64),
        _ => {}
    }
    let &[x, y] = args else { return None };
    let (a, b) = (x as u32, y as u32);
    match op {
        I32Eq | I64Eq => bool(x == y),
        I32Ne | I64Ne => bool(x != y),
        I32LtU | I64LtU => bool(x < y),
        I32GtU | I64GtU => bool(x > y),
        I32LeU | I64LeU => bool(x <= y),
        I32GeU | I64GeU => bool(x >= y),
        I32LtS => bool((a as i32) < b as i32),
        I32GtS => bool(a as i32 > b as i32),
        I32LeS => bool(a as i32 <= b as i32),
        I32GeS => bool(a as i32 >= b as i32),
        I64LtS => bool((x as i64) < y as i64),
        I64GtS => bool(x as i64 > y as i64),
        I64LeS => bool(x as i64 <= y as i64),
        I64GeS => bool(x as i64 >= y as i64),
        I32Add => int(a.wrapping_add(b)),
        I32Sub => int(a.wrapping_sub(b)),
        I32And => int(a & b),
        I32Or => int(a | b),
        I32Xor => int(a ^ b),
        I32Shl => int(a.wrapping_shl(b)),
        I32ShrU => int(a.wrapping_shr(b)),
        I32ShrS => int((a as i32).wrapping_shr(b) as u32),
        I64Add => long(x.wrapping_add(y)),
        I64Sub => long(x.wrapping_sub(y)),
        I64And => long(x & y),
        I64Or => long(x | y),
        I64Xor => long(x ^ y),
        I64Shl => long(x.wrapping_shl(b)),
        I64ShrU => long(x.wrapping_shr(b)),
        I64ShrS => long((x as i64).wrapping_shr(b) as u64),
        _ => None,
    }
}

/// Empty the blocks that can't be reached any more, so that their branches
/// don't count.
fn clear_unreachable(body: &mut FunctionBody) {
    let mut reached = vec![false; body.blocks.len()];
    reached[body.entry.index()] = true;
    let mut work = vec![body.entry];
    while let Some(b) = work.pop() {
        body.blocks[b].terminator.visit_successors(|s| {
            if !std::mem::replace(&mut reached[s.index()], true) {
                work.push(s);
            }
        });
    }
    for b in body.blocks.iter().collect::<Vec<_>>() {
        if !reached[b.index()] {
            let block = &mut body.blocks[b];
            block.insts.clear();
            block.terminator = Terminator::Unreachable;
        }
    }
}

/// Remove values that only unused values use, and parameters likewise.
fn remove_unused(body: &mut FunctionBody, safe_loads: &HashSet<Value>) {
    let p = Params::new(body);
    let mut used = vec![false; body.values.len()];
    let mut work: Vec<Value> = vec![];
    for (_, block) in body.blocks.entries() {
        work.extend(block.insts.iter().filter(|&&v| match &body.values[v] {
            ValueDef::Operator(op, ..) => !op.is_pure() && !matches!(op, Operator::GlobalGet { .. }) && !safe_loads.contains(&v),
            _ => false,
        }));
        match &block.terminator {
            Terminator::CondBr { cond: v, .. } | Terminator::Select { value: v, .. } => work.push(*v),
            Terminator::Return { values } => work.extend(values),
            _ => {}
        }
    }
    while let Some(v) = work.pop() {
        let v = body.resolve_alias(v);
        if std::mem::replace(&mut used[v.index()], true) {
            continue;
        }
        match &body.values[v] {
            ValueDef::Operator(_, args, _) => work.extend(&body.arg_pool[*args]),
            ValueDef::PickOutput(from, ..) => work.push(*from),
            ValueDef::BlockParam(b, ..) if *b != body.entry => work.extend(&p.args[p.number[&v] as usize]),
            _ => {}
        }
    }
    let kept: Vec<bool> = p.values.iter().map(|&v| used[body.resolve_alias(v).index()]).collect();
    p.retain(body, &kept);
    for b in body.blocks.iter().collect::<Vec<_>>() {
        body.blocks[b].insts.retain(|v| used[v.index()]);
    }
}

/// The most uses for which an operation with one operand is repeated at each. It
/// takes three bytes with its `local.get`. To share the result takes two bytes
/// to store it and two for each use after the first.
const MAX_REPEATED: u32 = 3;

/// Compute the result of a conversion or `eqz` where it's used if it has few
/// uses.
fn repeat_small_ops(body: &mut FunctionBody) {
    use Operator::*;
    let mut uses = vec![0u32; body.values.len()];
    for (_, block) in body.blocks.entries() {
        let mut count = |v: Value| uses[body.resolve_alias(v).index()] += 1;
        for &v in &block.insts {
            if let ValueDef::Operator(_, args, _) = &body.values[v] {
                body.arg_pool[*args].iter().for_each(|&a| count(a));
            }
        }
        block.terminator.visit_uses(&mut count);
    }
    // The operand of a repeated operation isn't repeated itself.
    let repeated = |body: &FunctionBody, mut v: Value| {
        let mut result = false;
        while let ValueDef::Operator(I32WrapI64 | I64ExtendI32U | I64ExtendI32S | I32Eqz | I64Eqz, args, _) = body.values[v] {
            if !(2..=MAX_REPEATED).contains(uses.get(v.index()).unwrap_or(&0)) {
                break;
            }
            result = !result;
            v = body.resolve_alias(body.arg_pool[args][0]);
        }
        result
    };
    let copy = |body: &mut FunctionBody, insts: &mut Vec<Value>, v: Value| {
        let copy = body.add_value(body.values[v].clone());
        insts.push(copy);
        copy
    };
    for b in body.blocks.iter().collect::<Vec<_>>() {
        let old = std::mem::take(&mut body.blocks[b].insts);
        let mut insts = Vec::with_capacity(old.len());
        for v in old {
            // The uses have copies.
            if repeated(body, v) {
                continue;
            }
            if let ValueDef::Operator(_, args, _) = body.values[v] {
                for i in 0..args.len() {
                    let a = body.resolve_alias(body.arg_pool[args][i]);
                    if repeated(body, a) {
                        body.arg_pool[args][i] = copy(body, &mut insts, a);
                    }
                }
            }
            insts.push(v);
        }
        let mut terminator = std::mem::take(&mut body.blocks[b].terminator);
        terminator.update_uses(|v| {
            let a = body.resolve_alias(*v);
            if repeated(body, a) {
                *v = copy(body, &mut insts, a);
            }
        });
        body.blocks[b].terminator = terminator;
        body.blocks[b].insts = insts;
    }
}

#[cfg(test)]
mod tests {
    use super::super::compact::compact;
    use super::super::compact::tests::{assert_same, callees, ops, run, validate, Rng};
    use super::*;
    use waffle::{Func, Module, SignatureData};

    const TAG: i64 = -0x7d << 32;

    /// Random bodies with two `i64` parameters, which call function 0 with the
    /// values they compute. Their memory has 64 bytes.
    struct Gen {
        rng: Rng,
        b: FunctionBody,
        cur: Block,
        longs: Vec<Value>,
        ints: Vec<Value>,
        size: u32,
    }

    impl Gen {
        fn new(seed: u64) -> Gen {
            let mut m = Module::empty();
            let sig = m.signatures.push(SignatureData { params: vec![Type::I64; 2], returns: vec![] });
            let b = FunctionBody::new(&m, sig);
            let longs = b.blocks[b.entry].params.iter().map(|p| p.1).collect();
            let mut g = Gen { rng: Rng(seed), cur: b.entry, b, longs, ints: vec![], size: 0 };
            g.int_const();
            g.statements(0);
            for v in g.longs.clone() {
                g.trace(v);
            }
            g.b.set_terminator(g.cur, Terminator::Return { values: vec![] });
            g.b.recompute_edges();
            g
        }

        fn below(&mut self, n: usize) -> usize {
            self.rng.below(n as u64) as usize
        }

        fn long(&mut self) -> Value {
            let i = self.below(self.longs.len());
            self.longs[i]
        }

        fn int(&mut self) -> Value {
            let i = self.below(self.ints.len());
            self.ints[i]
        }

        fn op(&mut self, op: Operator, args: &[Value], ty: Type) -> Value {
            let v = self.b.add_op(self.cur, op, args, &[ty]);
            if ty == Type::I64 { self.longs.push(v) } else { self.ints.push(v) }
            v
        }

        fn int_const(&mut self) -> Value {
            let value = [0, 1, 2, u32::MAX, 31, (TAG >> 32) as u32][self.below(6)];
            self.op(Operator::I32Const { value }, &[], Type::I32)
        }

        fn trace(&mut self, v: Value) {
            self.b.add_op(self.cur, Operator::Call { function_index: Func::new(0) }, &[v], &[]);
        }

        fn block(&mut self, params: usize) -> Block {
            let block = self.b.add_block();
            for _ in 0..params {
                let v = self.b.add_blockparam(block, Type::I64);
                self.longs.push(v);
            }
            block
        }

        fn target(&mut self, block: Block, args: usize) -> BlockTarget {
            BlockTarget { block, args: (0..args).map(|_| self.long()).collect() }
        }

        /// Whether the high word of a value is one of a few tags.
        fn tag_test(&mut self) -> Value {
            let x = self.long();
            let sh = self.op(Operator::I64Const { value: 32 }, &[], Type::I64);
            let hi = self.op(Operator::I64ShrU, &[x, sh], Type::I64);
            let hi = self.op(Operator::I32WrapI64, &[hi], Type::I32);
            let tag = (TAG >> 32) as u32 + self.below(2) as u32;
            let tag = self.op(Operator::I32Const { value: tag }, &[], Type::I32);
            let op = [Operator::I32Eq, Operator::I32Ne][self.below(2)];
            self.op(op, &[hi, tag], Type::I32)
        }

        /// A condition, often one that is related to those of earlier branches.
        fn condition(&mut self) -> Value {
            let recent = |g: &mut Self| {
                let n = g.ints.len().min(8);
                let back = g.below(n);
                g.ints[g.ints.len() - 1 - back]
            };
            let c = match self.below(6) {
                0 => self.int(),
                1 | 2 => self.tag_test(),
                3 => {
                    let c = recent(self);
                    self.op(Operator::I32Eqz, &[c], Type::I32)
                }
                _ => {
                    let op = [Operator::I32And, Operator::I32Or][self.below(2)];
                    let args = [recent(self), recent(self)];
                    self.op(op, &args, Type::I32)
                }
            };
            // Shows whether the condition is true.
            if self.below(2) == 0 {
                let c = recent(self);
                let c = self.op(Operator::I64ExtendI32U, &[c], Type::I64);
                self.trace(c);
            }
            c
        }

        fn statements(&mut self, depth: u32) {
            use Operator::*;
            for _ in 0..self.below(9) {
                self.size += 1;
                match self.below(if depth < 4 && self.size < 150 { 16 } else { 11 }) {
                    0 => {
                        let value = [0, 1, 32, u64::MAX, TAG as u64, TAG as u64 + 7][self.below(6)];
                        self.op(I64Const { value }, &[], Type::I64);
                    }
                    1 => drop(self.int_const()),
                    2 | 3 => {
                        let ops = [
                            I32Eq, I32Ne, I32And, I32Or, I32Xor, I32Add, I32Sub, I32Shl, I32ShrU, I32ShrS, I32LtS, I32LtU, I32GtS,
                            I32GtU, I32LeS, I32LeU, I32GeS, I32GeU,
                        ];
                        let op = ops[self.below(ops.len())];
                        let mut args = [self.int(), self.int()];
                        self.op(op, &args, Type::I32);
                        if self.below(3) == 0 {
                            args.reverse();
                            let v = self.op(op, &args, Type::I32);
                            let v = self.op(I64ExtendI32U, &[v], Type::I64);
                            self.trace(v);
                        }
                    }
                    4 => {
                        let ops = [I64And, I64Or, I64Xor, I64Add, I64Sub, I64Shl, I64ShrU, I64ShrS];
                        let op = ops[self.below(ops.len())];
                        let args = [self.long(), self.long()];
                        self.op(op, &args, Type::I64);
                    }
                    5 => {
                        let ops = [I64Eq, I64Ne, I64LtS, I64LtU, I64GtS, I64GtU, I64LeS, I64LeU, I64GeS, I64GeU];
                        let op = ops[self.below(ops.len())];
                        let args = [self.long(), self.long()];
                        self.op(op, &args, Type::I32);
                    }
                    6 => {
                        let (x, y, c) = (self.long(), self.long(), self.int());
                        match self.below(5) {
                            0 => self.op(I32WrapI64, &[x], Type::I32),
                            1 => self.op(I64ExtendI32U, &[c], Type::I64),
                            2 => self.op(I64ExtendI32S, &[c], Type::I64),
                            3 => self.op(I64Eqz, &[x], Type::I32),
                            _ => self.op(Select, &[x, y, c], Type::I64),
                        };
                    }
                    7 => {
                        let c = self.int();
                        self.op(I32Eqz, &[c], Type::I32);
                    }
                    8 => {
                        let v = self.long();
                        self.trace(v);
                    }
                    9 | 10 => {
                        // Addresses may be out of bounds, which ends the run.
                        let base = self.int();
                        let memory = waffle::MemoryArg { align: 0, offset: 8 * self.below(4) as u32, memory: waffle::Memory::new(0) };
                        if self.below(3) == 0 {
                            let v = self.long();
                            self.b.add_op(self.cur, I64Store { memory }, &[base, v], &[]);
                        } else {
                            self.op(I64Load { memory }, &[base], Type::I64);
                        }
                    }
                    11..=13 => {
                        let cond = self.condition();
                        let (longs, ints) = (self.longs.len(), self.ints.len());
                        let (yes, no) = (self.block(0), self.block(0));
                        let n = self.below(4);
                        let before = self.longs.clone();
                        let join = self.block(n);
                        let params = self.longs.split_off(before.len());
                        let goto = |block| BlockTarget { block, args: vec![] };
                        let mut arms = vec![yes, no];
                        let mut to = [goto(yes), goto(no)];
                        let direct = self.below(4);
                        if direct < 2 {
                            // To the block after the `if`.
                            to[direct] = self.target(join, n);
                            arms.remove(direct);
                        }
                        let [if_true, if_false] = to;
                        self.b.set_terminator(self.cur, Terminator::CondBr { cond, if_true, if_false });
                        for arm in arms {
                            self.cur = arm;
                            self.statements(depth + 1);
                            let end = match self.below(8) {
                                0 => Terminator::Return { values: vec![] },
                                _ => Terminator::Br { target: self.target(join, n) },
                            };
                            self.b.set_terminator(self.cur, end);
                            self.longs.truncate(longs);
                            self.ints.truncate(ints);
                        }
                        self.longs.extend(params);
                        self.cur = join;
                    }
                    14 => {
                        let (longs, ints) = (self.longs.len(), self.ints.len());
                        let first = self.target(Block::new(0), 3);
                        let head = self.block(3);
                        let params = self.longs[longs..].to_vec();
                        let (body, exit) = (self.block(0), self.block(0));
                        self.b.set_terminator(self.cur, Terminator::Br { target: BlockTarget { block: head, ..first } });
                        self.cur = head;
                        let c = self.op(I32WrapI64, &[params[0]], Type::I32);
                        let mask = self.op(I32Const { value: 3 }, &[], Type::I32);
                        let c = self.op(I32And, &[c, mask], Type::I32);
                        let goto = |block| BlockTarget { block, args: vec![] };
                        self.b.set_terminator(head, Terminator::CondBr { cond: c, if_true: goto(body), if_false: goto(exit) });
                        let (after_longs, after_ints) = (self.longs.len(), self.ints.len());
                        self.cur = body;
                        self.statements(depth + 1);
                        let one = self.op(I64Const { value: 1 }, &[], Type::I64);
                        let next = self.op(I64Sub, &[params[0], one], Type::I64);
                        let mut back = self.target(head, 3);
                        back.args[0] = next;
                        if self.below(2) == 0 {
                            back.args[1] = params[1];
                        }
                        self.b.set_terminator(self.cur, Terminator::Br { target: back });
                        self.longs.truncate(after_longs);
                        self.ints.truncate(after_ints);
                        self.cur = exit;
                        let _ = ints;
                    }
                    _ => {
                        let value = self.int();
                        let longs = self.longs.len();
                        let join = self.block(1);
                        let param = self.longs.split_off(longs);
                        let targets = (0..2).map(|_| self.target(join, 1)).collect();
                        let default = self.target(join, 1);
                        self.b.set_terminator(self.cur, Terminator::Select { value, targets, default });
                        self.longs.extend(param);
                        self.cur = join;
                    }
                }
            }
        }
    }

    #[test]
    fn simplified_bodies_do_the_same() {
        let (mut before, mut after, mut branches, mut left, mut calls, mut loads) = (0, 0, 0, 0, 0, [0; 2]);
        for seed in 1..=5_000u64 {
            let mut g = Gen::new(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(seed));
            g.b.validate().unwrap();
            let code = |b: &FunctionBody| b.compile().unwrap().into_raw_body();
            let count = |b: &FunctionBody| {
                b.blocks.values().filter(|b| matches!(b.terminator, Terminator::CondBr { .. } | Terminator::Select { .. })).count()
            };
            let raw = code(&g.b);
            validate(&raw);
            branches += count(&g.b);
            simplify(&mut g.b, &[]);
            g.b.validate().unwrap();
            left += count(&g.b);
            let simplified = code(&g.b);
            validate(&simplified);
            let compacted = compact(&simplified, 2, &callees(), &mut []).unwrap();
            validate(&compacted);
            let want = run(&raw);
            for (i, code) in [&raw, &simplified].into_iter().enumerate() {
                loads[i] += ops(code).iter().filter(|op| matches!(op, waffle::wasmparser::Operator::I64Load { .. })).count();
            }
            for got in [run(&simplified), run(&compacted)] {
                assert_same(&want, &got, seed);
            }
            before += raw.len();
            after += compacted.len();
            calls += want.0.len();
        }
        let ok = calls > 12_000 && left < branches * 9 / 10 && loads[1] < loads[0] && after < before * 3 / 4;
        assert!(ok, "{calls} calls, {branches} to {left} branches, {loads:?} loads, {before} to {after} bytes");
    }

    #[test]
    fn redundant_parameters_are_removed() {
        let mut m = Module::empty();
        let sig = m.signatures.push(SignatureData { params: vec![Type::I32, Type::I64], returns: vec![Type::I64] });
        let mut b = FunctionBody::new(&m, sig);
        let entry = b.entry;
        let (cond, x) = (b.blocks[entry].params[0].1, b.blocks[entry].params[1].1);
        let one = |b: &mut FunctionBody, at| b.add_op(at, Operator::I64Const { value: 1 }, &[], &[Type::I64]);
        // A loop whose parameters are: `x` on both edges, 1 on both edges, one
        // that changes, and one that is only passed around.
        let (head, latch, exit) = (b.add_block(), b.add_block(), b.add_block());
        let c = one(&mut b, entry);
        b.set_terminator(entry, Terminator::Br { target: BlockTarget { block: head, args: vec![x, c, x, x] } });
        let p: Vec<Value> = (0..4).map(|_| b.add_blockparam(head, Type::I64)).collect();
        let args = p.clone();
        b.set_terminator(
            head,
            Terminator::CondBr {
                cond,
                if_true: BlockTarget { block: latch, args },
                if_false: BlockTarget { block: exit, args: vec![] },
            },
        );
        let q: Vec<Value> = (0..4).map(|_| b.add_blockparam(latch, Type::I64)).collect();
        let sum = b.add_op(latch, Operator::I64Add, &[q[2], q[1]], &[Type::I64]);
        let c = one(&mut b, latch);
        b.set_terminator(latch, Terminator::Br { target: BlockTarget { block: head, args: vec![q[0], c, sum, q[2]] } });
        let sum = b.add_op(exit, Operator::I64Add, &[p[0], p[1]], &[Type::I64]);
        let sum = b.add_op(exit, Operator::I64Add, &[sum, p[2]], &[Type::I64]);
        b.set_terminator(exit, Terminator::Return { values: vec![sum] });
        b.recompute_edges();
        b.validate().unwrap();
        simplify(&mut b, &[]);
        b.validate().unwrap();
        assert_eq!(b.blocks[head].params.len(), 1);
        assert_eq!(b.blocks[latch].params.len(), 0);
        assert_eq!(b.resolve_alias(p[0]), x);
        assert_eq!(b.resolve_alias(q[2]), p[2]);
        assert!(matches!(b.values[b.resolve_alias(p[1])], ValueDef::Operator(Operator::I64Const { value: 1 }, ..)));
        b.compile().unwrap();
    }
}
