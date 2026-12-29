//! A prepass over a script's bytecode for numbers: which results are only
//! used modulo 2^32, and which variables accumulate values and so are likely to
//! leave int32.
//!
//! The analysis and the MIR builder predict that arithmetic on int32s gives an
//! int32. If a loop's accumulator overflows, compiled code exits, and it can't
//! come back while the variable holds a double.

use std::collections::{BTreeMap, BTreeSet};

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::bytecode::{JSOp, Script};
use crate::ids::{NameId, Pc, ScriptId, Site};
use crate::likelier::types::Names;
use crate::mir::opt::RECOVER_DEPTH;
use crate::mir::types::INT_LIM;
use crate::source::{Source, SourceObject};
use crate::wasm::baseline::layout;

/// A decoded op.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Op {
    pub pc: Pc,
    pub op: JSOp,
}

pub(crate) fn decode(script: &Script) -> Result<Vec<Op>, String> {
    let mut ops = vec![];
    let len = script.bytecode.len();
    let mut p = script.parser();
    loop {
        let pc = Pc::new(u32::try_from(len - p.remaining()).unwrap());
        let Some(op) = p.next_op() else { break };
        ops.push(Op { pc, op });
        let imm = usize::try_from(op.len()).unwrap() - 1;
        if imm > 0 && p.advance(imm).is_none() {
            return Err(format!("truncated {op:?} at {pc}"));
        }
    }
    Ok(ops)
}

/// The script's loops, `[header, end)`.
pub(crate) fn loops(script: &Script) -> BTreeMap<Pc, Pc> {
    crate::wasm::translate::scan_loop_intervals(script)
        .into_iter()
        .map(|(h, e)| (Pc::new(h), Pc::new(e)))
        .collect()
}

/// Which op uses which op's result, on the operand stack within a basic
/// block.
pub(crate) struct StackFlow {
    /// Per op: the op that produced each operand, or `None` for one the model
    /// does not follow (a stack shuffle, another block).
    pub operands: BTreeMap<Pc, Vec<Option<Pc>>>,
    /// Per producer: its uses, each an op and the operand's index from the
    /// top, or `None` for a use the model does not follow. Both copies that a
    /// `Dup` makes are its product.
    uses: BTreeMap<Pc, Vec<Option<(Pc, usize)>>>,
    /// Per producer of a number: a bound of its magnitude, if the bytecode
    /// has one (constants, masks, right shifts, and arithmetic on those). An
    /// int32 is at most `INT32_MAG`.
    mag: BTreeMap<Pc, u64>,
    /// The non-negative integer constants.
    nonneg: BTreeMap<Pc, u64>,
}

const INT32_MAG: u64 = 1 << 31;

impl StackFlow {
    pub fn of(script: &Script, ops: &[Op]) -> StackFlow {
        let leaders = layout::leaders(script);
        let mut f = StackFlow {
            operands: BTreeMap::new(),
            uses: BTreeMap::new(),
            mag: BTreeMap::new(),
            nonneg: BTreeMap::new(),
        };
        let mut stack: Vec<Option<Pc>> = vec![];
        let forget = |stack: &mut Vec<Option<Pc>>, uses: &mut BTreeMap<Pc, Vec<_>>| {
            for p in stack.drain(..).flatten() {
                uses.entry(p).or_default().push(None);
            }
        };
        for o in ops {
            if leaders.contains(&o.pc) {
                forget(&mut stack, &mut f.uses);
            }
            let (Some(nuses), ndefs) = (o.op.nuses(), o.op.ndefs()) else {
                forget(&mut stack, &mut f.uses);
                continue;
            };
            let nuses = nuses as usize;
            let simple = !matches!(
                o.op,
                JSOp::Dup | JSOp::Dup2 | JSOp::DupAt | JSOp::Swap | JSOp::Pick | JSOp::Unpick
            );
            if stack.len() < nuses {
                // Entered mid-stack (after a leader): the unknown values below.
                let missing = nuses - stack.len();
                stack.splice(0..0, std::iter::repeat_n(None, missing));
            }
            let operands = stack.split_off(stack.len() - nuses);
            for (i, p) in operands.iter().enumerate() {
                if let Some(p) = p {
                    let u = simple.then_some((o.pc, nuses - 1 - i));
                    f.uses.entry(*p).or_default().push(u);
                }
            }
            if let Some(m) = f.magnitude(script, o, &operands) {
                f.mag.insert(o.pc, m);
            }
            if let Some(c) = int_const(script, o).and_then(|c| u64::try_from(c).ok()) {
                f.nonneg.insert(o.pc, c);
            }
            f.operands.insert(o.pc, operands);
            for _ in 0..ndefs {
                stack.push(((ndefs == 1 && simple) || o.op == JSOp::Dup).then_some(o.pc));
            }
        }
        forget(&mut stack, &mut f.uses);
        f
    }

    /// The magnitude bound of operand `p` if it is an int32, or an exact sum
    /// or product of int32s that `mag` bounds.
    fn mag_of(&self, p: Option<Pc>) -> u64 {
        p.and_then(|p| self.mag.get(&p).copied()).unwrap_or(INT32_MAG)
    }

    fn magnitude(&self, script: &Script, o: &Op, operands: &[Option<Pc>]) -> Option<u64> {
        if let Some(c) = int_const(script, o) {
            return Some(c.unsigned_abs());
        }
        let bin = || (self.mag_of(operands[0]), self.mag_of(operands[1]));
        match o.op {
            JSOp::Add | JSOp::Sub => {
                let (x, y) = bin();
                Some(x.saturating_add(y))
            }
            JSOp::Mul => {
                let (x, y) = bin();
                Some(x.saturating_mul(y))
            }
            // `x & mask`, if the mask is not negative.
            JSOp::BitAnd => operands.iter().filter_map(|&p| self.nonneg.get(&p?)).min().copied(),
            JSOp::Rsh => Some(INT32_MAG >> (self.nonneg.get(&operands[1]?)? & 31)),
            _ => None,
        }
    }
}

/// The value of an integer constant op.
fn int_const(script: &Script, o: &Op) -> Option<i64> {
    let mut p = script.parser();
    p.advance(usize::try_from(o.pc.get()).unwrap() + 1)?;
    Some(match o.op {
        JSOp::Zero => 0,
        JSOp::One => 1,
        JSOp::Int8 => p.next_int8()?.into(),
        JSOp::Uint16 => p.next_uint16()?.into(),
        JSOp::Uint24 => p.next_uint24()?.into(),
        JSOp::Int32 => p.next_int32()?.into(),
        _ => return None,
    })
}

/// The `Add`, `Sub` and `Mul` ops whose result is consumed, directly on the
/// operand stack within its basic block, only by truncating ops (ToInt32 of it)
/// or by other such ops. On int32s, and on the results of such ops, the op is
/// exact as a double if its result's magnitude is at most 2^53, and ToInt32 of
/// an exact result is the result modulo 2^32: the int32 wrapping op. -0 and 0
/// have the same ToInt32.
///
/// An exit recomputes the exact values (`mir::opt`), up to `RECOVER_DEPTH`
/// levels deep.
pub(crate) fn int32_demand(flow: &StackFlow, ops: &[Op]) -> BTreeSet<Pc> {
    let op_at: BTreeMap<Pc, JSOp> = ops.iter().map(|o| (o.pc, o.op)).collect();
    let arithmetic = |op: JSOp| matches!(op, JSOp::Add | JSOp::Sub | JSOp::Mul);
    let mut depth: BTreeMap<Pc, u32> = BTreeMap::new();
    for o in ops.iter().filter(|o| arithmetic(o.op)) {
        let below = flow.operands.get(&o.pc).into_iter().flatten().flatten();
        let d = below.filter_map(|p| depth.get(p)).max().copied().unwrap_or(0);
        depth.insert(o.pc, d + 1);
    }
    let mut ok = BTreeSet::new();
    // Consumers come after producers: walk backward so a consuming op's
    // verdict is known first.
    for o in ops.iter().rev().filter(|o| arithmetic(o.op)) {
        let exact = flow.mag.get(&o.pc).is_some_and(|&m| m <= INT_LIM.unsigned_abs());
        if !exact || depth[&o.pc] > RECOVER_DEPTH {
            continue;
        }
        let Some(uses) = flow.uses.get(&o.pc) else {
            continue;
        };
        let demanded = |u: &Option<(Pc, usize)>| u.is_some_and(|(c, _)| is_bitop(op_at[&c]) || ok.contains(&c));
        if !uses.is_empty() && uses.iter().all(demanded) {
            ok.insert(o.pc);
        }
    }
    ok
}

/// Whether `op` converts its number operands to int32.
fn is_bitop(op: JSOp) -> bool {
    matches!(
        op,
        JSOp::BitOr | JSOp::BitAnd | JSOp::BitXor | JSOp::Lsh | JSOp::Rsh | JSOp::Ursh | JSOp::BitNot
    )
}

/// Adding less than this in each step takes thousands of steps to leave int32.
const SMALL_STEP: u64 = 1 << 20;

/// How many operations of an expression the walks below follow. They recurse,
/// and generated code can have sums of thousands of terms.
const MAX_DEPTH: u32 = 32;

/// A value read from a variable, and changed by `+`, `-` and `*`.
struct Accumulated {
    /// Whether it is multiplied.
    product: bool,
    /// A bound of the magnitude that is added.
    step: u64,
}

impl Accumulated {
    fn may_overflow(&self) -> bool {
        self.product || self.step >= SMALL_STEP
    }
}

/// How the value of `p` changes the variable that `read` recognizes a read of,
/// or `None` if it doesn't depend on it by arithmetic alone.
fn accumulated(
    flow: &StackFlow,
    op_at: &BTreeMap<Pc, JSOp>,
    read: &dyn Fn(Pc) -> bool,
    p: Option<Pc>,
    depth: u32,
) -> Option<Accumulated> {
    let p = p.filter(|_| depth < MAX_DEPTH)?;
    let op = op_at[&p];
    if !matches!(op, JSOp::Add | JSOp::Sub | JSOp::Mul) {
        return read(p).then_some(Accumulated { product: false, step: 0 });
    }
    let o = &flow.operands[&p];
    (0..2).find_map(|i| {
        let a = accumulated(flow, op_at, read, o[i], depth + 1)?;
        Some(Accumulated {
            product: a.product || op == JSOp::Mul,
            step: a.step.saturating_add(flow.mag_of(o[1 - i])),
        })
    })
}

/// Whether a comparison of a sum with the value of `p` makes it a position
/// (compared with a length) rather than a total (compared with a large limit).
fn is_position_limit(flow: &StackFlow, op_at: &BTreeMap<Pc, JSOp>, p: Option<Pc>) -> bool {
    !p.is_some_and(|p| op_at[&p] == JSOp::Double || flow.mag.get(&p).is_some_and(|&m| m >= 1 << 29))
}

/// What a script's accumulating locals and formals are.
#[derive(Default)]
pub(crate) struct Accumulators {
    /// The frame slots (`local_ix` and `arg_ix`), by the header of the loop.
    pub slots: BTreeSet<(Pc, usize)>,
    /// The ops that compute the assigned values.
    pub values: BTreeSet<Pc>,
}

/// The frame slots that accumulate numbers in a loop: the loop assigns the slot
/// a sum of itself and a value that is not a small constant, or a multiple of
/// itself, possibly reduced by `%`. Such a value often leaves int32, and MIR
/// has no way back into an int32 loop then, so its loop param is an `F64`
/// instead.
///
/// Slots that the loop uses for anything but arithmetic are left out: int32
/// uses (element keys, bitwise ops) would need a conversion, and so would any
/// that boxes the value (calls, stores).
pub(crate) fn accumulators(
    flow: &StackFlow,
    script: &Script,
    ops: &[Op],
    loops: &BTreeMap<Pc, Pc>,
    nargs: u32,
) -> Accumulators {
    let mut out = Accumulators::default();
    if loops.is_empty() {
        return out;
    }
    let op_at: BTreeMap<Pc, JSOp> = ops.iter().map(|o| (o.pc, o.op)).collect();
    let slot = |pc: Pc| {
        let mut p = script.parser();
        p.advance(usize::try_from(pc.get()).unwrap() + 1)?;
        match op_at[&pc] {
            JSOp::GetLocal | JSOp::SetLocal => Some(1 + (nargs + p.next_uint24()?) as usize),
            JSOp::GetArg | JSOp::SetArg => Some(1 + usize::from(p.next_uint16()?)),
            _ => None,
        }
    };
    // Whether the value that `p` produces is only used for arithmetic, returned
    // or assigned to a slot.
    fn arithmetic(flow: &StackFlow, op_at: &BTreeMap<Pc, JSOp>, p: Pc, product: bool, depth: u32) -> bool {
        depth < MAX_DEPTH && flow.uses.get(&p).into_iter().flatten().all(|u| {
            let &Some((c, i)) = u else { return false };
            match op_at[&c] {
                JSOp::Pop | JSOp::Return | JSOp::SetRval | JSOp::SetLocal | JSOp::SetArg => true,
                JSOp::Div => true,
                JSOp::Add | JSOp::Sub | JSOp::Mul | JSOp::Mod => arithmetic(flow, op_at, c, product, depth + 1),
                JSOp::Lt | JSOp::Le | JSOp::Gt | JSOp::Ge => {
                    product || !is_position_limit(flow, op_at, flow.operands[&c][i])
                }
                _ => false,
            }
        })
    }
    let mut accesses: BTreeMap<usize, Vec<Pc>> = BTreeMap::new();
    for o in ops {
        if let Some(ix) = slot(o.pc) {
            accesses.entry(ix).or_default().push(o.pc);
        }
    }
    // By slot and `product`: the accesses that aren't only for arithmetic.
    let mut other_uses: BTreeMap<(usize, bool), Vec<Pc>> = BTreeMap::new();
    for o in ops.iter().filter(|o| matches!(o.op, JSOp::SetLocal | JSOp::SetArg)) {
        let ix = slot(o.pc).expect("a slot");
        let value = flow.operands[&o.pc][0];
        let reduced = value.filter(|v| op_at[v] == JSOp::Mod);
        let sum = reduced.map_or(value, |m| flow.operands[&m][0]);
        let read = |p: Pc| matches!(op_at[&p], JSOp::GetLocal | JSOp::GetArg) && slot(p) == Some(ix);
        let Some(a) = accumulated(flow, &op_at, &read, sum, 0) else {
            continue;
        };
        if !a.may_overflow() || (reduced.is_some() && !a.product) {
            continue;
        }
        let other = other_uses.entry((ix, a.product)).or_insert_with(|| {
            let all = accesses[&ix].iter().copied();
            all.filter(|&g| !arithmetic(flow, &op_at, g, a.product, 0)).collect()
        });
        for (&h, &end) in loops.range(..=o.pc).filter(|(_, &end)| o.pc < end) {
            let first = other.partition_point(|&g| g < h);
            if other.get(first).is_none_or(|&g| g >= end) {
                out.slots.insert((h, ix));
                out.values.extend(value);
            }
        }
    }
    out
}

/// The `+`, `-` and `*` ops of all scripts whose results the analysis should
/// expect to leave int32: those of [`accumulators`], and those that accumulate
/// in a property or a global (`this.total += x`).
///
/// Properties and globals are left out if any script uses one of that name as
/// an int32 or a position.
pub(crate) fn accumulating_values(source: &Source, names: &mut Names) -> HashSet<Site> {
    let mut out = HashSet::default();
    let mut named: HashMap<NameId, Vec<Site>> = HashMap::default();
    let mut int_names: HashSet<NameId> = HashSet::default();
    for (id, obj) in source.objects() {
        let SourceObject::Script(script) = obj else {
            continue;
        };
        let Ok(ops) = decode(script) else { continue };
        let sid = ScriptId::new(id.id());
        let flow = StackFlow::of(script, &ops);
        let fl = layout::FrameLayout::of(script);
        let local = accumulators(&flow, script, &ops, &loops(script), fl.nargs);
        out.extend(local.values.iter().map(|&pc| Site::new(sid, pc)));

        let op_at: BTreeMap<Pc, JSOp> = ops.iter().map(|o| (o.pc, o.op)).collect();
        let imm = |pc: Pc| {
            let mut p = script.parser();
            p.advance(usize::try_from(pc.get()).unwrap() + 1)?;
            p.next_uint32()
        };
        let mut name = |pc: Pc| {
            let &gc = script.gcthings.get(imm(pc)? as usize)?;
            if gc.is_other() {
                return None;
            }
            match source.object(gc) {
                SourceObject::String(s) => Some(names.intern(s)),
                _ => None,
            }
        };
        // The locals that the script uses as an int32 or a position.
        let bytes = |pc: Pc, op: JSOp| {
            let at = usize::try_from(pc.get()).unwrap();
            &script.bytecode[at + 1..at + usize::try_from(op.len()).unwrap()]
        };
        let int_locals: HashSet<&[u8]> = ops
            .iter()
            .filter(|o| o.op == JSOp::GetLocal && int_use(&flow, &op_at, o.pc, &|_| false, 0))
            .map(|o| bytes(o.pc, o.op))
            .collect();
        let to_int_local = |pc: Pc| int_locals.contains(bytes(pc, op_at[&pc]));
        for o in &ops {
            match o.op {
                JSOp::GetProp | JSOp::GetGName => {
                    if int_use(&flow, &op_at, o.pc, &to_int_local, 0) {
                        int_names.extend(name(o.pc));
                    }
                }
                JSOp::SetProp | JSOp::StrictSetProp | JSOp::SetGName | JSOp::StrictSetGName => {
                    let operands = &flow.operands[&o.pc];
                    let value = operands[1];
                    let gname = matches!(o.op, JSOp::SetGName | JSOp::StrictSetGName);
                    // The same receiver: both copies of a `Dup`, or two reads
                    // of one slot.
                    let same = |a: Option<Pc>, b: Option<Pc>| match (a, b) {
                        (Some(a), Some(b)) => {
                            a == b
                                || (matches!(op_at[&a], JSOp::GetLocal | JSOp::GetArg)
                                    && op_at[&a] == op_at[&b]
                                    && bytes(a, op_at[&a]) == bytes(b, op_at[&b]))
                        }
                        _ => false,
                    };
                    let read = |p: Pc| match op_at[&p] {
                        JSOp::GetGName => gname && imm(p) == imm(o.pc),
                        JSOp::GetProp => !gname && imm(p) == imm(o.pc) && same(flow.operands[&p][0], operands[0]),
                        _ => false,
                    };
                    if accumulated(&flow, &op_at, &read, value, 0).is_some_and(|a| a.may_overflow()) {
                        if let (Some(n), Some(v)) = (name(o.pc), value) {
                            named.entry(n).or_default().push(Site::new(sid, v));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    named.retain(|n, _| !int_names.contains(n));
    out.extend(named.into_values().flatten());
    out
}

/// Whether the number that `p` produces is used as an int32 or a position:
/// directly, as part of a sum, or through a local that `int_local` recognizes a
/// write of.
fn int_use(
    flow: &StackFlow,
    op_at: &BTreeMap<Pc, JSOp>,
    p: Pc,
    int_local: &dyn Fn(Pc) -> bool,
    depth: u32,
) -> bool {
    depth >= MAX_DEPTH || flow.uses.get(&p).into_iter().flatten().flatten().any(|&(c, i)| match op_at[&c] {
        op if is_bitop(op) => true,
        JSOp::GetElem => i == 0,
        JSOp::SetElem | JSOp::StrictSetElem => i == 1,
        JSOp::Add | JSOp::Sub | JSOp::Mul | JSOp::Mod => int_use(flow, op_at, c, int_local, depth + 1),
        JSOp::Lt | JSOp::Le | JSOp::Gt | JSOp::Ge => is_position_limit(flow, op_at, flow.operands[&c][i]),
        JSOp::SetLocal | JSOp::InitLexical => int_local(c),
        _ => false,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const GET: [u8; 4] = [JSOp::GetLocal as u8, 0, 0, 0];
    const SET: [u8; 4] = [JSOp::SetLocal as u8, 0, 0, 0];
    const ARG: [u8; 3] = [JSOp::GetArg as u8, 0, 0];
    const POP: [u8; 1] = [JSOp::Pop as u8];

    /// Whether `code`, the body of a loop, accumulates in local 0.
    fn accumulates(code: &[&[u8]]) -> bool {
        let mut bytecode = code.concat();
        let end = Pc::new(u32::try_from(bytecode.len()).unwrap());
        bytecode.push(JSOp::RetRval as u8);
        let script = Script {
            bytecode,
            addr: 0,
            gcthings: vec![],
            resume_offsets: vec![],
            try_notes: vec![],
            scope_notes: vec![],
            body_scope: None,
            nargs: 1,
            is_generator_or_async: false,
            is_class_ctor: false,
            strict: true,
            has_mapped_args: false,
            pos: None,
        };
        let ops = decode(&script).unwrap();
        let flow = StackFlow::of(&script, &ops);
        let loops = BTreeMap::from([(Pc::new(0), end)]);
        let found = accumulators(&flow, &script, &ops, &loops, 1).slots;
        assert!(found.is_empty() || found == BTreeSet::from([(Pc::new(0), 2)]), "{found:?}");
        !found.is_empty()
    }

    #[test]
    fn accumulating_locals() {
        let op = |o: JSOp| [o as u8];
        let small = [JSOp::Int8 as u8, 7];
        // `x += arg`, `x = arg - x`, `x *= 7` and `x = (x * 7) % arg`.
        assert!(accumulates(&[&GET, &ARG, &op(JSOp::Add), &SET, &POP]));
        assert!(accumulates(&[&ARG, &GET, &op(JSOp::Sub), &SET, &POP]));
        assert!(accumulates(&[&GET, &small, &op(JSOp::Mul), &SET, &POP]));
        assert!(accumulates(&[&GET, &small, &op(JSOp::Mul), &ARG, &op(JSOp::Mod), &SET, &POP]));
        // `x += 7`, `x += arg & 7`, `x = (x + arg) % arg` and `x = arg`.
        assert!(!accumulates(&[&GET, &small, &op(JSOp::Add), &SET, &POP]));
        assert!(!accumulates(&[&GET, &ARG, &small, &op(JSOp::BitAnd), &op(JSOp::Add), &SET, &POP]));
        assert!(!accumulates(&[&GET, &ARG, &op(JSOp::Add), &ARG, &op(JSOp::Mod), &SET, &POP]));
        assert!(!accumulates(&[&ARG, &SET, &POP]));
        // `x += arg`, and `arg[x]`, `arg[x + 7]`, `x & 7` or `x < arg`.
        let sum: [&[u8]; 5] = [&GET, &ARG, &op(JSOp::Add), &SET, &POP];
        let with = |more: &[&[u8]]| accumulates(&[&sum[..], more].concat());
        assert!(!with(&[&ARG, &GET, &op(JSOp::GetElem), &POP]));
        assert!(!with(&[&ARG, &GET, &small, &op(JSOp::Add), &op(JSOp::GetElem), &POP]));
        assert!(!with(&[&GET, &small, &op(JSOp::BitAnd), &POP]));
        assert!(!with(&[&GET, &ARG, &op(JSOp::Lt), &POP]));
        // `x += arg`, and `x < 1073741824` or `x / arg`.
        let large = [JSOp::Int32 as u8, 0, 0, 0, 0x40];
        assert!(with(&[&GET, &large, &op(JSOp::Lt), &POP]));
        assert!(with(&[&GET, &ARG, &op(JSOp::Div), &POP]));
    }

    /// A sum of thousands of terms doesn't overflow the stack.
    #[test]
    fn deep_expressions() {
        let mut code: Vec<&[u8]> = vec![&GET];
        for _ in 0..100_000 {
            code.extend([&ARG[..], &[JSOp::Add as u8]]);
        }
        code.extend([&SET[..], &POP]);
        assert!(!accumulates(&code));
    }
}
