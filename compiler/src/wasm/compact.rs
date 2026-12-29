//! Makes encoded function bodies smaller.
//!
//! - Constants that a body uses often are kept in locals, because `local.get`
//!   is shorter than most constants.
//! - A value stays on the operand stack from the instruction that sets a local
//!   to the one that reads it, if the code in between allows it. Without other
//!   uses, the local isn't set at all.
//! - Values that nothing reads aren't stored in a local.
//! - A value that is moved to another local stays in the same one where possible
//!   (`coalesce`).
//! - Unneeded blocks and branches are removed, and an `if` around a branch
//!   becomes a `br_if`.
//! - Locals are declared in one group per type, and unused ones are dropped.
//!
//! This relies on two properties of waffle's code: all blocks have the empty
//! type, and the operand stack is empty where a block starts or ends.

use rustc_hash::FxHashMap as HashMap;
use std::cmp::Reverse;
use waffle::wasmparser::{BinaryReader, BinaryReaderError, BlockType, FunctionBody as BodyReader, Operator as Op, ValType};

use super::encode::{leb128, Site};

/// The maximum number of constants to keep in locals. With more, the code gets
/// smaller but the compressed code gets larger.
const MAX_SHARED: usize = 4;
/// The number of locals that `local.get` can name with one byte.
const ONE_BYTE_LOCALS: usize = 128;
/// The bytes that `local.set` and possibly a group of declarations take.
const SET_BYTES: usize = 4;
const GET_BYTES: usize = 2;

/// The number of earlier `local.set`s to look at for each `local.get`.
const MAX_SEARCH: usize = 16;

/// The types of locals, in the order in which they are declared.
pub(super) const TYPES: &[ValType] = &[ValType::I64, ValType::I32, ValType::F64, ValType::F32, ValType::V128];

const BR: u8 = 0x0C;
const BR_IF: u8 = 0x0D;
const BR_TABLE: u8 = 0x0E;
const DROP: u8 = 0x1A;
const LOCAL_GET: u8 = 0x20;
const LOCAL_SET: u8 = 0x21;
const LOCAL_TEE: u8 = 0x22;
const I32_EQZ: u8 = 0x45;

/// The number of a block, `loop` or `if`. Label 0 is the function.
pub(super) type Label = u32;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Kind {
    Get(u32),
    Set(u32),
    Tee(u32),
    Drop,
    /// An index into `Code::constants`.
    Const(u32),
    Eqz,
    Block(Label),
    Loop(Label),
    If(Label),
    Else(Label),
    End(Label),
    Br(Label),
    BrIf(Label),
    /// `i32.eqz` and `br_if`.
    BrUnless(Label),
    /// An index into `Code::tables`.
    BrTable(u32),
    /// An instruction with an immediate to patch.
    Patched,
    /// `return` or `unreachable`.
    Exit,
    Other,
    Removed,
}

impl Kind {
    /// Whether the locals that are live after the instruction aren't those that
    /// are live before it.
    fn is_control(self) -> bool {
        use Kind::*;
        matches!(self, If(_) | Else(_) | End(_) | Br(_) | BrIf(_) | BrUnless(_) | BrTable(_) | Exit)
    }
}

#[derive(Clone, Copy)]
pub(super) struct Inst {
    pub(super) kind: Kind,
    /// The number of operands and results.
    pub(super) pops: u32,
    pub(super) pushes: u32,
    pub(super) start: u32,
    pub(super) end: u32,
}

/// Where control goes after a block's end. Branches to the block go there too,
/// except for a `loop`.
#[derive(Clone, Copy, Default)]
struct Exit {
    /// The outermost block that ends at the same place.
    last: Label,
    /// The outermost one that isn't a `loop`, for branches.
    target: Option<Label>,
}

/// The number of operands and results of the functions that a body calls, by
/// function index, and of the signatures of its indirect calls.
#[derive(Default)]
pub struct Calls {
    pub functions: HashMap<u32, (u32, u32)>,
    pub signatures: HashMap<u32, (u32, u32)>,
}

struct Constant {
    ty: ValType,
    bits: u64,
    uses: usize,
    /// The first use.
    start: u32,
    end: u32,
}

/// Which locals are live where.
pub(super) struct Liveness {
    /// Whether the local of each `local.get`, `local.set` and `local.tee` is
    /// read later, before it is set again.
    pub(super) live: Vec<bool>,
    /// The number of words in a set of locals.
    words: usize,
    entry: Vec<u64>,
    /// The sets where branches to each label go.
    at: Vec<u64>,
    /// The sets after each instruction that may branch, that is reached by
    /// branches or that ends the code before it, in reverse order.
    after: Vec<u64>,
}

fn members(set: &[u64]) -> impl Iterator<Item = u32> + '_ {
    set.iter().enumerate().flat_map(|(i, &word)| {
        let mut left = word;
        std::iter::from_fn(move || {
            let bit = left.trailing_zeros();
            left &= left.wrapping_sub(1);
            (bit < 64).then_some(i as u32 * 64 + bit)
        })
    })
}

impl Liveness {
    pub(super) fn at_entry(&self) -> impl Iterator<Item = u32> + '_ {
        members(&self.entry)
    }

    pub(super) fn at(&self, l: Label) -> impl Iterator<Item = u32> + '_ {
        members(&self.at[l as usize * self.words..][..self.words])
    }

    pub(super) fn after(&self) -> impl Iterator<Item = impl Iterator<Item = u32> + '_> + '_ {
        self.after.rchunks_exact(self.words).map(members)
    }
}

/// The new numbers of the locals.
struct Locals {
    number: Vec<u32>,
    /// The local of each constant that has one, and these constants in order.
    constant: Vec<Option<u32>>,
    shared: Vec<usize>,
    groups: Vec<(u32, ValType)>,
}

pub(super) struct Code {
    pub(super) insts: Vec<Inst>,
    constants: Vec<Constant>,
    /// The targets of each `br_table`, with the default at the end.
    pub(super) tables: Vec<Vec<Label>>,
    /// The instructions that open, divide and end each block.
    pub(super) open: Vec<usize>,
    els: Vec<Option<usize>>,
    end: Vec<usize>,
    /// The types of the locals that aren't parameters.
    pub(super) declared: Vec<ValType>,
}

/// Rewrite `code`, a body with `params` parameters. `sites` are its immediates
/// to patch, in order, and get their new places. Returns `None` if the body has
/// something that waffle doesn't emit for scripts.
pub fn compact(code: &[u8], params: u32, calls: &Calls, sites: &mut [Site]) -> Option<Vec<u8>> {
    let mut c = Code::parse(code, calls, sites).ok()??;
    c.simplify_blocks();
    let uses = c.simplify_locals(params, code);
    let locals = c.assign_locals(params, &uses);
    Some(c.emit(code, sites, &locals))
}

/// The number of operands and results of an instruction with the opcode `byte`.
fn arity(op: &Op, byte: u8, calls: &Calls) -> Option<(u32, u32)> {
    Some(match op {
        Op::Call { function_index } => *calls.functions.get(function_index)?,
        Op::CallIndirect { type_index, .. } => *calls.signatures.get(type_index)?,
        // The values of a `return` don't matter, as no code follows it.
        Op::Unreachable | Op::Return | Op::Nop => (0, 0),
        Op::Block { .. } | Op::Loop { .. } | Op::Else | Op::End | Op::Br { .. } => (0, 0),
        Op::If { .. } | Op::BrIf { .. } | Op::BrTable { .. } | Op::Drop | Op::LocalSet { .. } | Op::GlobalSet { .. } => (1, 0),
        Op::LocalTee { .. } => (1, 1),
        Op::LocalGet { .. } | Op::GlobalGet { .. } | Op::MemorySize { .. } => (0, 1),
        Op::Select | Op::TypedSelect { .. } => (3, 1),
        _ => match byte {
            // Loads, stores and constants.
            0x28..=0x35 => (1, 1),
            0x36..=0x3E => (2, 0),
            0x41..=0x44 => (0, 1),
            // Unary operations: `eqz`, counting bits, on floats, conversions.
            0x45 | 0x50 | 0x67..=0x69 | 0x79..=0x7B | 0x8B..=0x91 | 0x99..=0x9F | 0xA7..=0xC4 => (1, 1),
            0x46..=0x66 | 0x6A..=0xA6 => (2, 1),
            _ => match op {
                Op::I32TruncSatF32S
                | Op::I32TruncSatF32U
                | Op::I32TruncSatF64S
                | Op::I32TruncSatF64U
                | Op::I64TruncSatF32S
                | Op::I64TruncSatF32U
                | Op::I64TruncSatF64S
                | Op::I64TruncSatF64U => (1, 1),
                Op::MemoryCopy { .. } | Op::MemoryFill { .. } => (3, 0),
                _ => return None,
            },
        },
    })
}

impl Code {
    fn parse(code: &[u8], calls: &Calls, sites: &[Site]) -> Result<Option<Code>, BinaryReaderError> {
        let reader = BodyReader::new(BinaryReader::new(code, 0));
        let mut declared = vec![];
        for group in reader.get_locals_reader()? {
            let (n, ty) = group?;
            if !TYPES.contains(&ty) {
                return Ok(None);
            }
            declared.extend((0..n).map(|_| ty));
        }
        let mut c = Code {
            insts: Vec::with_capacity(code.len() / 2),
            constants: vec![],
            tables: vec![],
            open: vec![0],
            els: vec![None],
            end: vec![0],
            declared,
        };
        let mut index: HashMap<(ValType, u64), u32> = HashMap::default();
        let mut around: Vec<Label> = vec![0];
        let mut next_site = sites.iter().map(|s| s.start).peekable();
        let mut ops = reader.get_operators_reader()?;
        while !ops.eof() {
            let (op, start) = ops.read_with_offset()?;
            let (start, end) = (start as u32, ops.original_position() as u32);
            let at = c.insts.len();
            let target = |around: &[Label], depth: u32| around[around.len() - 1 - depth as usize];
            let mut enter = |c: &mut Code, blockty: BlockType| {
                let label = c.open.len() as Label;
                around.push(label);
                c.open.push(at);
                c.els.push(None);
                c.end.push(0);
                (blockty == BlockType::Empty).then_some(label)
            };
            let mut constant = |c: &mut Code, ty, bits| {
                let i = *index.entry((ty, bits)).or_insert_with(|| {
                    c.constants.push(Constant { ty, bits, uses: 0, start, end });
                    c.constants.len() as u32 - 1
                });
                c.constants[i as usize].uses += 1;
                Kind::Const(i)
            };
            let Some((pops, pushes)) = arity(&op, code[start as usize], calls) else { return Ok(None) };
            let kind = if next_site.next_if(|&s| s < end as usize).is_some() {
                Some(Kind::Patched)
            } else {
                match op {
                    Op::LocalGet { local_index } => Some(Kind::Get(local_index)),
                    Op::LocalSet { local_index } => Some(Kind::Set(local_index)),
                    Op::LocalTee { local_index } => Some(Kind::Tee(local_index)),
                    Op::I32Const { value } => Some(constant(&mut c, ValType::I32, u64::from(value as u32))),
                    Op::I64Const { value } => Some(constant(&mut c, ValType::I64, value as u64)),
                    Op::F64Const { value } => Some(constant(&mut c, ValType::F64, value.bits())),
                    Op::I32Eqz => Some(Kind::Eqz),
                    Op::Block { blockty } => enter(&mut c, blockty).map(Kind::Block),
                    Op::Loop { blockty } => enter(&mut c, blockty).map(Kind::Loop),
                    Op::If { blockty } => enter(&mut c, blockty).map(Kind::If),
                    Op::Else => {
                        let label = target(&around, 0);
                        c.els[label as usize] = Some(at);
                        Some(Kind::Else(label))
                    }
                    Op::End => {
                        let label = around.pop().unwrap();
                        c.end[label as usize] = at;
                        Some(Kind::End(label))
                    }
                    Op::Br { relative_depth } => Some(Kind::Br(target(&around, relative_depth))),
                    Op::BrIf { relative_depth } => Some(Kind::BrIf(target(&around, relative_depth))),
                    Op::BrTable { targets } => {
                        let depths: Result<Vec<u32>, _> = targets.targets().chain([Ok(targets.default())]).collect();
                        c.tables.push(depths?.into_iter().map(|d| target(&around, d)).collect());
                        Some(Kind::BrTable(c.tables.len() as u32 - 1))
                    }
                    Op::Return | Op::Unreachable => Some(Kind::Exit),
                    _ => Some(Kind::Other),
                }
            };
            let Some(kind) = kind else { return Ok(None) };
            c.insts.push(Inst { kind, pops, pushes, start, end });
        }
        Ok(Some(c))
    }

    /// The first instruction after `i` that isn't removed.
    fn next(&self, i: usize) -> usize {
        i + 1 + self.insts[i + 1..].iter().position(|x| x.kind != Kind::Removed).unwrap()
    }

    /// The block that ends, or whose first half ends, right after `i`.
    fn ends_after(&self, i: usize) -> Option<Label> {
        match self.insts[self.next(i)].kind {
            Kind::End(l) | Kind::Else(l) if l != 0 => Some(l),
            _ => None,
        }
    }

    /// Goes backwards, so all branches to a block and everything after its end
    /// are done when its start is reached.
    fn simplify_blocks(&mut self) {
        let mut exits = vec![Exit::default(); self.open.len()];
        let mut branches = vec![0u32; self.open.len()];
        let is_loop: Vec<bool> = self.open.iter().map(|&i| matches!(self.insts[i].kind, Kind::Loop(_))).collect();
        let retarget = |exits: &[Exit], l: Label| if l == 0 || is_loop[l as usize] { l } else { exits[l as usize].target.unwrap() };
        for i in (0..self.insts.len()).rev() {
            match self.insts[i].kind {
                Kind::End(l) if l != 0 => {
                    let outer = self.ends_after(i).map(|o| exits[o as usize]);
                    let is_loop = is_loop[l as usize];
                    exits[l as usize] = Exit {
                        last: outer.map_or(l, |o| o.last),
                        target: outer.and_then(|o| o.target).or((!is_loop).then_some(l)),
                    };
                }
                Kind::Br(l) => {
                    let falls_through = self
                        .ends_after(i)
                        .is_some_and(|o| l != 0 && !is_loop[l as usize] && exits[o as usize].last == exits[l as usize].last);
                    if falls_through {
                        self.insts[i].kind = Kind::Removed;
                    } else {
                        let l = retarget(&exits, l);
                        branches[l as usize] += 1;
                        self.insts[i].kind = Kind::Br(l);
                    }
                }
                Kind::BrIf(l) => {
                    let l = retarget(&exits, l);
                    branches[l as usize] += 1;
                    self.insts[i].kind = Kind::BrIf(l);
                }
                Kind::BrTable(t) => {
                    for l in &mut self.tables[t as usize] {
                        *l = retarget(&exits, *l);
                        branches[*l as usize] += 1;
                    }
                }
                Kind::Block(l) if branches[l as usize] == 0 => self.remove(&[i, self.end[l as usize]]),
                Kind::If(l) => self.simplify_if(i, l, branches[l as usize] != 0),
                _ => {}
            }
        }
    }

    fn remove(&mut self, insts: &[usize]) {
        for &i in insts {
            self.insts[i].kind = Kind::Removed;
        }
    }

    fn simplify_if(&mut self, i: usize, l: Label, targeted: bool) {
        let end = self.end[l as usize];
        let els = self.els[l as usize];
        let first = self.next(i);
        if let (Kind::Br(to), false) = (self.insts[first].kind, targeted) {
            if self.next(first) == els.unwrap_or(end) {
                self.insts[i].kind = Kind::BrIf(to);
                self.remove(&[first, els.unwrap_or(end), end]);
                return;
            }
        }
        let Some(els) = els else { return };
        let first = self.next(els);
        if first == end {
            self.remove(&[els]);
        } else if let (Kind::Br(to), false) = (self.insts[first].kind, targeted) {
            if self.next(first) == end && self.insts[i - 1].kind == Kind::Eqz {
                self.insts[i].kind = Kind::BrIf(to);
                self.remove(&[i - 1, els, first, end]);
            } else if self.next(first) == end {
                self.insts[i].kind = Kind::BrUnless(to);
                self.remove(&[els, first, end]);
            }
        }
    }

    /// Returns the number of uses of each local, parameters included.
    fn simplify_locals(&mut self, params: u32, code: &[u8]) -> Vec<u32> {
        let n = params as usize + self.declared.len();
        let mut live = self.liveness(n).live;
        for (inst, live) in self.insts.iter_mut().zip(&live) {
            match inst.kind {
                Kind::Set(_) if !live => inst.kind = Kind::Drop,
                Kind::Tee(_) if !live => inst.kind = Kind::Removed,
                _ => {}
            }
        }
        self.keep_on_stack(n, &mut live);
        self.coalesce(params, code);
        let mut uses = vec![0u32; params as usize + self.declared.len()];
        for inst in &self.insts {
            if let Kind::Get(l) | Kind::Set(l) | Kind::Tee(l) = inst.kind {
                uses[l as usize] += 1;
            }
        }
        uses
    }

    pub(super) fn has_else(&self, l: Label) -> bool {
        self.els[l as usize].is_some_and(|e| self.insts[e].kind != Kind::Removed)
    }

    pub(super) fn liveness(&self, locals: usize) -> Liveness {
        let words = locals.div_ceil(64).max(1);
        let mut after = vec![];
        let mut result = vec![false; self.insts.len()];
        // The live locals where branches to a label go, and at the start of the
        // second half of an `if`.
        let mut at = vec![0u64; self.open.len() * words];
        let mut at_else = vec![0u64; self.open.len() * words];
        let of = |l: Label| l as usize * words..(l as usize + 1) * words;
        let mut live = vec![0u64; words];
        let add = |live: &mut [u64], from: &[u64]| live.iter_mut().zip(from).for_each(|(a, b)| *a |= b);
        loop {
            let mut changed = false;
            live.fill(0);
            after.clear();
            for (i, inst) in self.insts.iter().enumerate().rev() {
                if inst.kind.is_control() {
                    after.extend_from_slice(&live);
                }
                match inst.kind {
                    Kind::Get(l) | Kind::Set(l) | Kind::Tee(l) => {
                        let (word, bit) = (&mut live[l as usize / 64], 1 << (l % 64));
                        result[i] = *word & bit != 0;
                        *word = if matches!(inst.kind, Kind::Get(_)) { *word | bit } else { *word & !bit };
                    }
                    Kind::End(l) if l == 0 || matches!(self.insts[self.open[l as usize]].kind, Kind::Loop(_)) => {}
                    Kind::End(l) => at[of(l)].copy_from_slice(&live),
                    Kind::Else(l) => {
                        at_else[of(l)].copy_from_slice(&live);
                        live.copy_from_slice(&at[of(l)]);
                    }
                    Kind::If(l) => {
                        add(&mut live, if self.has_else(l) { &at_else[of(l)] } else { &at[of(l)] });
                    }
                    Kind::Loop(l) => {
                        changed |= at[of(l)] != live;
                        at[of(l)].copy_from_slice(&live);
                    }
                    Kind::Br(l) => live.copy_from_slice(&at[of(l)]),
                    Kind::BrIf(l) | Kind::BrUnless(l) => add(&mut live, &at[of(l)]),
                    Kind::BrTable(t) => {
                        live.fill(0);
                        for &l in &self.tables[t as usize] {
                            add(&mut live, &at[of(l)]);
                        }
                    }
                    Kind::Exit => live.fill(0),
                    _ => {}
                }
            }
            if !changed {
                return Liveness { live: result, words, entry: live, at, after };
            }
        }
    }

    /// If parallel moves start at `i`, that is `local.get`s or constants and as
    /// many `local.set`s after them, sort them so that the values that may still be on
    /// the stack come first, in the order in which they were computed. `computed`
    /// returns where that was. Returns the end of the moves, or `i`.
    fn sort_moves(&mut self, i: usize, live: &mut [bool], computed: impl Fn(u32) -> Option<usize>) -> usize {
        let run = |from: usize, set: bool| {
            let is = |k: Kind| if set { matches!(k, Kind::Set(_)) } else { matches!(k, Kind::Get(_) | Kind::Const(_)) };
            from + self.insts[from..].iter().take_while(|x| is(x.kind)).count()
        };
        let sets = run(i, false);
        let n = sets - i;
        let end = run(sets, true);
        if n < 2 || end - sets != n {
            return i;
        }
        let mut moves: Vec<(Inst, bool, Inst)> = (0..n).map(|k| (self.insts[i + k], live[i + k], self.insts[end - 1 - k])).collect();
        moves.sort_by_key(|(get, ..)| match get.kind {
            Kind::Get(l) => computed(l).unwrap_or(usize::MAX),
            _ => usize::MAX,
        });
        // Moves from a local to itself are removed, so the local stays live.
        let is_same = |get: Inst, set: Inst| matches!((get.kind, set.kind), (Kind::Get(a), Kind::Set(b)) if a == b);
        let kept: Vec<Kind> = moves.iter().filter(|m| is_same(m.0, m.2)).map(|m| m.0.kind).collect();
        for (k, (get, get_live, set)) in moves.into_iter().enumerate() {
            let same = is_same(get, set);
            let get_live = get_live || kept.contains(&get.kind);
            let or_removed = |inst: Inst| if same { Inst { kind: Kind::Removed, ..inst } } else { inst };
            (self.insts[i + k], live[i + k]) = (or_removed(get), get_live);
            self.insts[end - 1 - k] = or_removed(set);
        }
        end
    }

    /// Remove `local.get`s of values that can stay on the stack since they were
    /// computed. The code in between must leave the stack as it was and not use
    /// what is on it.
    fn keep_on_stack(&mut self, locals: usize, live: &mut [bool]) {
        /// A `local.set`, with the height of the stack after it.
        struct Set {
            local: u32,
            at: usize,
            height: i32,
        }
        // The sets that aren't in a block that has ended, and after which the
        // stack hasn't been lower. So their heights don't decrease.
        let mut sets: Vec<Set> = vec![];
        // The number of sets before each block around the current instruction,
        // and the height there.
        let mut around: Vec<(usize, i32)> = vec![];
        let mut last_set = vec![usize::MAX; locals];
        let mut last_get = vec![0; locals];
        let mut last_branch = 0;
        let mut moves_end = 0;
        let mut height = 0i32;
        for i in 0..self.insts.len() {
            let first = around.last().map_or(0, |a| a.0);
            if i >= moves_end {
                moves_end = self.sort_moves(i, live, |l| {
                    let set = last_set[l as usize];
                    sets[first..].iter().rev().take(MAX_SEARCH).any(|s| s.at == set).then_some(set)
                });
            }
            let inst = self.insts[i];
            match inst.kind {
                Kind::Removed => continue,
                Kind::Get(l) => {
                    let same_height = sets[first..].iter().rev().take(MAX_SEARCH).take_while(|s| s.height == height);
                    if let Some(back) = same_height.into_iter().position(|s| s.local == l && s.at == last_set[l as usize]) {
                        let at = sets.len() - 1 - back;
                        let set = sets[at].at;
                        // Where a branch goes, the local may be read, too.
                        let only_use = !live[i] && last_get[l as usize] < set && last_branch < set;
                        self.insts[set] = if only_use {
                            Inst { kind: Kind::Removed, ..self.insts[set] }
                        } else {
                            Inst { kind: Kind::Tee(l), pushes: 1, ..self.insts[set] }
                        };
                        self.insts[i].kind = Kind::Removed;
                        // The values computed since then are above this one now.
                        sets.remove(at);
                        sets[at..].iter_mut().for_each(|s| s.height += 1);
                        last_get[l as usize] = i;
                        height += 1;
                        continue;
                    }
                    last_get[l as usize] = i;
                }
                Kind::Set(l) | Kind::Tee(l) => last_set[l as usize] = i,
                Kind::Br(_) | Kind::BrIf(_) | Kind::BrUnless(_) | Kind::BrTable(_) => last_branch = i,
                _ => {}
            }
            height -= inst.pops as i32;
            while sets.len() > first && sets.last().is_some_and(|s| s.height > height) {
                sets.pop();
            }
            height += inst.pushes as i32;
            match inst.kind {
                Kind::Set(local) => sets.push(Set { local, at: i, height }),
                Kind::Block(_) | Kind::Loop(_) | Kind::If(_) => around.push((sets.len(), height)),
                Kind::Else(_) | Kind::End(_) | Kind::Br(_) | Kind::BrTable(_) | Kind::Exit => {
                    // What follows a branch in a block isn't reached.
                    let (first, h) = around.last().copied().unwrap_or_default();
                    sets.truncate(first);
                    height = h;
                    if matches!(inst.kind, Kind::End(_)) {
                        around.pop();
                    }
                }
                _ => {}
            }
        }
    }

    /// Pick the constants to share and number the locals.
    fn assign_locals(&self, params: u32, uses: &[u32]) -> Locals {
        let mut shared: Vec<(usize, usize)> = vec![];
        for (i, c) in self.constants.iter().enumerate() {
            let len = (c.end - c.start) as usize;
            let saved = (c.uses * len).saturating_sub(len + SET_BYTES + c.uses * GET_BYTES);
            if saved > 0 {
                shared.push((saved, i));
            }
        }
        shared.sort_unstable_by_key(|&(saved, i)| (Reverse(saved), i));
        shared.truncate(MAX_SHARED);
        // The same order in all bodies compresses slightly better.
        shared.sort_unstable_by_key(|&(_, i)| Reverse(self.constants[i].bits));

        let mut locals = Locals {
            number: (0..params).chain(self.declared.iter().map(|_| 0)).collect(),
            constant: vec![None; self.constants.len()],
            shared: vec![],
            groups: vec![],
        };
        let mut next = params;
        for &ty in TYPES {
            let first = next;
            for &(_, i) in shared.iter().filter(|&&(_, i)| self.constants[i].ty == ty) {
                locals.constant[i] = Some(next);
                locals.shared.push(i);
                next += 1;
            }
            let all = self.declared.iter().enumerate().map(|(i, &t)| (i + params as usize, t));
            let mut used: Vec<usize> = all.filter(|&(l, t)| t == ty && uses[l] != 0).map(|(l, _)| l).collect();
            if uses.len() > ONE_BYTE_LOCALS {
                used.sort_by_key(|&l| Reverse(uses[l]));
            }
            for l in used {
                locals.number[l] = next;
                next += 1;
            }
            if next != first {
                locals.groups.push((next - first, ty));
            }
        }
        locals
    }

    fn emit(&self, code: &[u8], sites: &mut [Site], locals: &Locals) -> Vec<u8> {
        let mut out = Vec::with_capacity(code.len());
        let copy = |out: &mut Vec<u8>, start: u32, end: u32| out.extend_from_slice(&code[start as usize..end as usize]);
        let op = |out: &mut Vec<u8>, op: u8, n: u32| {
            out.push(op);
            leb128(out, n);
        };
        leb128(&mut out, locals.groups.len() as u32);
        for &(n, ty) in &locals.groups {
            leb128(&mut out, n);
            out.push(match ty {
                ValType::I32 => 0x7F,
                ValType::I64 => 0x7E,
                ValType::F32 => 0x7D,
                ValType::F64 => 0x7C,
                _ => 0x7B,
            });
        }
        for &i in &locals.shared {
            copy(&mut out, self.constants[i].start, self.constants[i].end);
            op(&mut out, LOCAL_SET, locals.constant[i].unwrap());
        }
        // The number of blocks around each block, and around the instruction.
        let mut depths = vec![0u32; self.open.len()];
        let mut depth = 0;
        let mut sites = sites.iter_mut();
        for inst in &self.insts {
            match inst.kind {
                Kind::Get(l) => op(&mut out, LOCAL_GET, locals.number[l as usize]),
                Kind::Set(l) => op(&mut out, LOCAL_SET, locals.number[l as usize]),
                Kind::Tee(l) => op(&mut out, LOCAL_TEE, locals.number[l as usize]),
                Kind::Drop => out.push(DROP),
                Kind::Const(i) => match locals.constant[i as usize] {
                    Some(l) => op(&mut out, LOCAL_GET, l),
                    None => copy(&mut out, inst.start, inst.end),
                },
                Kind::Block(l) | Kind::Loop(l) | Kind::If(l) => {
                    depth += 1;
                    depths[l as usize] = depth;
                    copy(&mut out, inst.start, inst.end);
                }
                Kind::End(l) => {
                    depth -= u32::from(l != 0);
                    copy(&mut out, inst.start, inst.end);
                }
                Kind::Br(l) => op(&mut out, BR, depth - depths[l as usize]),
                Kind::BrIf(l) => op(&mut out, BR_IF, depth - depths[l as usize]),
                Kind::BrUnless(l) => {
                    out.push(I32_EQZ);
                    op(&mut out, BR_IF, depth - depths[l as usize]);
                }
                Kind::BrTable(t) => {
                    let targets = &self.tables[t as usize];
                    op(&mut out, BR_TABLE, targets.len() as u32 - 1);
                    for &l in targets {
                        leb128(&mut out, depth - depths[l as usize]);
                    }
                }
                Kind::Patched => {
                    let at = out.len();
                    copy(&mut out, inst.start, inst.end);
                    let s = sites.next().unwrap();
                    s.start = at + s.start - inst.start as usize;
                    s.end = at + s.end - inst.start as usize;
                }
                Kind::Eqz | Kind::Else(_) | Kind::Exit | Kind::Other => copy(&mut out, inst.start, inst.end),
                Kind::Removed => {}
            }
        }
        out
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use wasm_encoder::{
        BlockType as Ty, CodeSection, EntityType, Function, FunctionSection, ImportSection, Instruction as I, MemorySection,
        MemoryType, Module, TypeSection, ValType as V,
    };

    const PARAMS: u32 = 2;
    const TAG: i64 = -0x7d << 32;

    /// A body with two `i64` parameters. The locals are four `i64`s and an `i32`.
    fn encode(insts: &[I]) -> Vec<u8> {
        let mut f = Function::new([(1, V::I64), (1, V::I32), (1, V::I64), (1, V::I64), (1, V::I64)]);
        for i in insts {
            f.instruction(i);
        }
        f.instruction(&I::End);
        f.into_raw_body()
    }

    pub fn validate(body: &[u8]) {
        let mut types = TypeSection::new();
        types.ty().function([V::I64, V::I64], []);
        types.ty().function([V::I64], []);
        let mut imports = ImportSection::new();
        imports.import("m", "trace", EntityType::Function(1));
        let mut funcs = FunctionSection::new();
        funcs.function(0);
        let mut code = CodeSection::new();
        code.raw(body);
        let mut m = Module::new();
        let mut memory = MemorySection::new();
        memory.memory(MemoryType { minimum: 1, maximum: None, memory64: false, shared: false, page_size_log2: None });
        m.section(&types).section(&imports).section(&funcs).section(&memory).section(&code);
        waffle::wasmparser::validate(&m.finish()).unwrap();
    }

    pub fn callees() -> Calls {
        Calls { functions: [(0, (1, 0))].into_iter().collect(), ..Calls::default() }
    }

    pub fn ops(body: &[u8]) -> Vec<Op<'_>> {
        let reader = BodyReader::new(BinaryReader::new(body, 0));
        reader.get_operators_reader().unwrap().into_iter().map(|op| op.unwrap()).collect()
    }

    /// The first 100 arguments of the calls that `body` makes, and whether it
    /// returned within the limit of steps. An access out of bounds of the
    /// memory, which has 64 bytes, is the last call.
    pub fn run(body: &[u8]) -> (Vec<i64>, bool) {
        let ops = ops(body);
        let mut els = vec![0; ops.len()];
        let mut end = vec![0; ops.len()];
        let mut open = vec![];
        for (i, op) in ops.iter().enumerate() {
            match op {
                Op::Block { .. } | Op::Loop { .. } | Op::If { .. } => open.push(i),
                Op::Else => els[*open.last().unwrap()] = i,
                Op::End => {
                    if let Some(o) = open.pop() {
                        end[o] = i;
                    }
                }
                _ => {}
            }
        }
        let n = PARAMS + ops_locals(body);
        let mut locals = vec![0i64; n as usize];
        (locals[0], locals[1]) = (5, TAG);
        // `blocks` has each block's start and the height of the stack there.
        let (mut stack, mut blocks, mut calls): (Vec<i64>, Vec<(usize, usize)>, Vec<i64>) = (vec![], vec![], vec![]);
        let mut memory = [0u8; 64];
        let mut pc = 0;
        for _ in 0..20_000 {
            let mut branch = None;
            match &ops[pc] {
                Op::LocalGet { local_index } => stack.push(locals[*local_index as usize]),
                Op::LocalSet { local_index } => locals[*local_index as usize] = stack.pop().unwrap(),
                Op::LocalTee { local_index } => locals[*local_index as usize] = *stack.last().unwrap(),
                Op::I64Const { value } => stack.push(*value),
                Op::I32Const { value } => stack.push(i64::from(*value as u32)),
                Op::I64Load { memarg } | Op::I64Store { memarg } => {
                    let value = matches!(ops[pc], Op::I64Store { .. }).then(|| stack.pop().unwrap());
                    let at = stack.pop().unwrap() as usize + memarg.offset as usize;
                    let Some(bytes) = memory.get_mut(at..at + 8) else {
                        calls.push(i64::MIN + 99);
                        return (calls, true);
                    };
                    match value {
                        Some(v) => bytes.copy_from_slice(&v.to_le_bytes()),
                        None => stack.push(i64::from_le_bytes(bytes.try_into().unwrap())),
                    }
                }
                Op::Select => {
                    let (c, y) = (stack.pop().unwrap(), stack.pop().unwrap());
                    if c == 0 {
                        *stack.last_mut().unwrap() = y;
                    }
                }
                Op::I64Eqz | Op::I32Eqz => *stack.last_mut().unwrap() = i64::from(*stack.last().unwrap() == 0),
                Op::I32WrapI64 => *stack.last_mut().unwrap() &= 0xFFFF_FFFF,
                Op::I64ExtendI32U => {}
                Op::I64ExtendI32S => *stack.last_mut().unwrap() = i64::from(*stack.last().unwrap() as i32),
                Op::Drop => drop(stack.pop().unwrap()),
                Op::Call { .. } => {
                    calls.push(stack.pop().unwrap());
                    if calls.len() == 100 {
                        return (calls, true);
                    }
                }
                Op::Block { .. } | Op::Loop { .. } => blocks.push((pc, stack.len())),
                Op::If { .. } => {
                    let condition = stack.pop().unwrap();
                    blocks.push((pc, stack.len()));
                    if condition == 0 {
                        // The `end` closes the block.
                        pc = if els[pc] != 0 { els[pc] } else { end[pc] - 1 };
                    }
                }
                Op::Else => pc = end[blocks.last().unwrap().0] - 1,
                Op::End if blocks.is_empty() => return (calls, true),
                Op::End => assert_eq!(blocks.pop().unwrap().1, stack.len()),
                Op::Return => return (calls, true),
                Op::Br { relative_depth } => branch = Some(*relative_depth),
                Op::BrIf { relative_depth } => branch = (stack.pop().unwrap() != 0).then_some(*relative_depth),
                Op::BrTable { targets } => {
                    let i = stack.pop().unwrap() as usize;
                    branch = Some(targets.targets().nth(i).map_or(targets.default(), |t| t.unwrap()));
                }
                op => {
                    let (y, x) = (stack.pop().unwrap(), stack.pop().unwrap());
                    stack.push(binary(op, x, y));
                }
            }
            if let Some(depth) = branch {
                blocks.truncate(blocks.len() - depth as usize);
                let (block, height) = blocks.pop().unwrap();
                stack.truncate(height);
                // A `loop` starts again, and enters its block.
                pc = if matches!(ops[block], Op::Loop { .. }) { block } else { end[block] + 1 };
            } else {
                pc += 1;
            }
        }
        (calls, false)
    }

    /// `i32`s are zero-extended.
    fn binary(op: &Op, x: i64, y: i64) -> i64 {
        let (a, b, ux, uy) = (x as i32, y as i32, x as u64, y as u64);
        let int = |v: i32| i64::from(v as u32);
        match op {
            Op::I64Add => x.wrapping_add(y),
            Op::I64Sub => x.wrapping_sub(y),
            Op::I64And => x & y,
            Op::I64Or => x | y,
            Op::I64Xor => x ^ y,
            Op::I64Shl => x << (y & 63),
            Op::I64ShrU => (ux >> (y & 63)) as i64,
            Op::I64ShrS => x >> (y & 63),
            Op::I32Add => int(a.wrapping_add(b)),
            Op::I32Sub => int(a.wrapping_sub(b)),
            Op::I32And => int(a & b),
            Op::I32Or => int(a | b),
            Op::I32Xor => int(a ^ b),
            Op::I32Shl => int(a << (b & 31)),
            Op::I32ShrU => int((a as u32 >> (b & 31)) as i32),
            Op::I32ShrS => int(a >> (b & 31)),
            Op::I32Eq | Op::I64Eq => (x == y).into(),
            Op::I32Ne | Op::I64Ne => (x != y).into(),
            Op::I64LtS => (x < y).into(),
            Op::I64GtS => (x > y).into(),
            Op::I64LeS => (x <= y).into(),
            Op::I64GeS => (x >= y).into(),
            Op::I32LtS => (a < b).into(),
            Op::I32GtS => (a > b).into(),
            Op::I32LeS => (a <= b).into(),
            Op::I32GeS => (a >= b).into(),
            Op::I32LtU | Op::I64LtU => (ux < uy).into(),
            Op::I32GtU | Op::I64GtU => (ux > uy).into(),
            Op::I32LeU | Op::I64LeU => (ux <= uy).into(),
            Op::I32GeU | Op::I64GeU => (ux >= uy).into(),
            op => unreachable!("{op:?}"),
        }
    }

    /// A loop that runs out of steps may get further in one of the bodies.
    pub fn assert_same(want: &(Vec<i64>, bool), got: &(Vec<i64>, bool), seed: u64) {
        let ((want, done), (got, also_done)) = (want, got);
        let n = if *done && *also_done { want.len().max(got.len()) } else { want.len().min(got.len()) };
        assert!(want.get(..n).is_some() && want.get(..n) == got.get(..n), "seed {seed}: {want:?} {got:?}");
        assert!(!done || *also_done, "seed {seed}");
    }

    fn ops_locals(body: &[u8]) -> u32 {
        let reader = BodyReader::new(BinaryReader::new(body, 0));
        reader.get_locals_reader().unwrap().into_iter().map(|g| g.unwrap().0).sum()
    }

    pub struct Rng(pub u64);

    impl Rng {
        pub fn below(&mut self, n: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            (self.0 >> 20) % n
        }

        fn local(&mut self) -> u32 {
            [0, 1, 2, 4, 5, 6][self.below(6) as usize]
        }

        fn condition(&mut self, out: &mut Vec<I<'static>>) {
            out.extend([I::LocalGet(self.local()), I::I32WrapI64]);
            out.extend((0..self.below(3)).map(|_| I::I32Eqz));
        }

        /// Statements inside `depth` blocks. The last one may be a branch.
        fn statements(&mut self, depth: u32, out: &mut Vec<I<'static>>) {
            for _ in 0..self.below(5) {
                match self.below(if depth < 6 { 21 } else { 7 }) {
                    0 | 1 => out.extend([I::LocalGet(self.local()), I::Call(0)]),
                    2 => out.extend([I::I64Const([TAG, 1, -1, 1 << 40][self.below(4) as usize]), I::LocalSet(self.local())]),
                    3 => {
                        let (a, b) = (self.local(), self.local());
                        out.extend([I::LocalGet(a), I::I64Const(TAG), I::I64Add, I::LocalSet(b), I::LocalGet(b), I::Call(0)]);
                    }
                    4 => {
                        let l = self.local();
                        out.extend([I::LocalGet(l), I::I64Const(-1), I::I64Add, I::LocalSet(l)]);
                    }
                    5 if depth > 0 => {
                        self.condition(out);
                        out.push(I::BrIf(self.below(depth.into()) as u32));
                    }
                    5 | 6 => {
                        self.condition(out);
                        out.extend([I::LocalSet(3), I::LocalGet(3), I::Drop]);
                    }
                    7 | 8 => self.block(I::Block(Ty::Empty), depth, out),
                    9 => self.block(I::Loop(Ty::Empty), depth, out),
                    // A move with other instructions between its two halves.
                    17 | 18 => {
                        out.push(I::LocalGet(self.local()));
                        for _ in 0..=self.below(2) {
                            out.extend([I::LocalGet(self.local()), I::I64Const(9), I::I64Add, I::LocalSet(self.local())]);
                        }
                        out.push(I::LocalSet(self.local()));
                    }
                    // A copy that is read after another value was computed and
                    // moved.
                    19 | 20 => {
                        let copy = self.local();
                        out.extend([I::LocalGet(self.local()), I::LocalSet(copy)]);
                        let (a, b) = (self.local(), self.local());
                        out.extend([I::LocalGet(self.local()), I::I64Const(11), I::I64Add, I::LocalSet(a)]);
                        out.extend([I::LocalGet(a), I::LocalSet(b), I::LocalGet(copy), I::Call(0)]);
                        if self.below(2) == 0 {
                            out.extend([I::LocalGet(a), I::Call(0), I::LocalGet(b), I::Call(0)]);
                        }
                    }
                    // Parallel moves, some of them of values that were just
                    // computed.
                    15 | 16 => {
                        for _ in 0..self.below(4) {
                            out.extend([I::LocalGet(self.local()), I::I64Const(5), I::I64Add, I::LocalSet(self.local())]);
                        }
                        let n = self.below(5);
                        let below = self.below(3) == 0;
                        if below {
                            out.extend([I::LocalGet(self.local()), I::I64Const(7), I::I64Add]);
                        }
                        for _ in 0..n {
                            out.push(if self.below(5) == 0 { I::I64Const(TAG) } else { I::LocalGet(self.local()) });
                        }
                        out.extend((0..n + u64::from(below)).map(|_| I::LocalSet(self.local())));
                    }
                    // A local that is set above an operand, and read above that
                    // one or a later one.
                    13 | 14 => {
                        let (a, b) = (self.local(), self.local());
                        out.extend([I::LocalGet(b), I::LocalGet(a), I::I64Const(1), I::I64Add, I::LocalSet(a)]);
                        if self.below(2) == 0 {
                            out.extend([I::Call(0), I::LocalGet(b)]);
                        }
                        out.extend([I::LocalGet(a), I::I64Add, I::Call(0)]);
                    }
                    // Values that may stay on the stack.
                    11 | 12 => {
                        let (a, b) = (self.local(), self.local());
                        out.extend([I::LocalGet(self.local()), I::I64Const(1), I::I64Add, I::LocalSet(a)]);
                        if self.below(2) == 0 {
                            self.statements(depth, out);
                            if matches!(out.last(), Some(I::Br(_) | I::BrTable(..) | I::Return)) {
                                return;
                            }
                        }
                        out.extend([I::LocalGet(self.local()), I::I64Const(3), I::I64Add, I::LocalSet(b)]);
                        out.extend([I::LocalGet(a), I::LocalGet(b), I::I64Add, I::Call(0)]);
                    }
                    _ => {
                        self.condition(out);
                        self.block(I::If(Ty::Empty), depth, out);
                    }
                }
            }
            if depth > 0 {
                let mut target = || self.below(depth.into()) as u32;
                match target() % 4 {
                    _ if out.len() > 400 => {}
                    0 | 1 => out.push(I::Br(target())),
                    2 => {
                        let targets = vec![target(), target()];
                        let default = target();
                        out.extend([I::LocalGet(0), I::I32WrapI64, I::BrTable(targets.into(), default)]);
                    }
                    _ => {}
                }
            } else if self.below(2) == 0 {
                out.push(I::Return);
            }
        }

        fn block(&mut self, start: I<'static>, depth: u32, out: &mut Vec<I<'static>>) {
            let is_if = matches!(start, I::If(_));
            out.push(start);
            self.statements(depth + 1, out);
            if is_if && self.below(2) == 0 {
                out.push(I::Else);
                self.statements(depth + 1, out);
            }
            out.push(I::End);
        }
    }

    #[test]
    fn compacted_code_does_the_same() {
        let (mut before, mut after, mut finished, mut calls) = (0, 0, 0, 0);
        for seed in 1..=20_000 {
            let mut insts = vec![];
            Rng(0x9E37_79B9_7F4A_7C15u64.wrapping_mul(seed)).statements(0, &mut insts);
            let body = encode(&insts);
            validate(&body);
            let compacted = compact(&body, PARAMS, &callees(), &mut []).unwrap();
            validate(&compacted);
            assert!(compacted.len() <= body.len(), "seed {seed}");
            let (want, done) = run(&body);
            let (got, compacted_done) = run(&compacted);
            assert_same(&(want.clone(), done), &(got, compacted_done), seed);
            before += body.len();
            after += compacted.len();
            finished += usize::from(done);
            calls += want.len();
        }
        assert!(finished > 10_000 && calls > 20_000 && after < before * 9 / 10, "{finished} {calls} {before} {after}");
    }

    #[test]
    fn unneeded_blocks_and_locals_are_removed() {
        use I::*;
        let e = Ty::Empty;
        let body = encode(&[
            // Two blocks that end together, and one that isn't left.
            Block(e), Block(e), Block(e), LocalGet(0), Call(0), End,
            // An `if` around a branch, and one that branches in its second half.
            LocalGet(3), If(e), Br(1), End,
            LocalGet(3), If(e), LocalGet(1), Call(0), Else, Br(2), End,
            // The local is used again, and then not.
            LocalGet(0), LocalSet(4), LocalGet(4), Call(0),
            LocalGet(4), LocalSet(5), LocalGet(5), Call(0),
            Br(1), End, End,
        ]);
        let got = compact(&body, PARAMS, &callees(), &mut []).unwrap();
        let mut want = Function::new([(1, V::I64), (1, V::I32)]);
        for i in [
            Block(e), LocalGet(0), Call(0),
            LocalGet(3), BrIf(0),
            LocalGet(3), I32Eqz, BrIf(0), LocalGet(1), Call(0),
            LocalGet(0), LocalTee(2), Call(0),
            LocalGet(2), Call(0),
            End, End,
        ] {
            want.instruction(&i);
        }
        assert_eq!(ops(&got), ops(&want.into_raw_body()));
        validate(&got);
    }

    /// Checks that `insts` does the same when compacted, and returns how often the
    /// compacted code sets a local.
    fn sets_left(insts: &[I]) -> usize {
        let body = encode(insts);
        let got = compact(&body, PARAMS, &callees(), &mut []).unwrap();
        validate(&got);
        assert_eq!(run(&got), run(&body), "{:?}", ops(&got));
        ops(&got).iter().filter(|op| matches!(op, Op::LocalSet { .. } | Op::LocalTee { .. })).count()
    }

    /// Sets local `to` to the sum of local `from` and `n`.
    fn add(from: u32, n: i64, to: u32) -> [I<'static>; 4] {
        [I::LocalGet(from), I::I64Const(n), I::I64Add, I::LocalSet(to)]
    }

    fn print(l: u32) -> [I<'static>; 2] {
        [I::LocalGet(l), I::Call(0)]
    }

    #[test]
    fn values_stay_on_the_stack() {
        use I::*;
        // Two operands, and moves that are in another order than the values.
        let mut body = [add(0, 1, 4), add(0, 2, 5), [LocalGet(4), LocalGet(5), I64Add, Call(0)]].concat();
        body.extend([add(0, 3, 4), add(0, 4, 5)].concat());
        body.extend([LocalGet(1), LocalGet(5), LocalGet(4), LocalSet(0), LocalSet(1), LocalSet(6)]);
        body.extend([print(0), print(1), print(6)].concat());
        assert_eq!(sets_left(&body), 2);
    }

    #[test]
    fn moved_values_stay_in_their_local() {
        use I::*;
        let e = Ty::Empty;
        // Both halves of the `if` compute the value of local 6 in another local.
        let mut body = vec![LocalGet(0), I32WrapI64, If(e)];
        for (l, last) in [(4, Else), (5, End)] {
            body.extend(add(0, 1, l));
            body.extend([print(l), print(l), [LocalGet(l), LocalSet(6)]].concat());
            body.push(last);
        }
        body.extend([print(6), print(6)].concat());
        assert_eq!(sets_left(&body), 2);
        // The parameter 0 is only used for the value of the parameter 1, which
        // is passed in another local.
        let mut body = vec![LocalGet(1), I32WrapI64, If(e), LocalGet(1), LocalSet(0), Else];
        body.extend(add(1, 1, 0));
        body.push(End);
        body.extend([print(0), print(0)].concat());
        assert_eq!(sets_left(&body), 2);
        // Both values are needed after the move.
        let mut body = vec![LocalGet(0), LocalSet(4)];
        body.extend(add(4, 1, 4));
        body.extend([print(4), print(4), print(0), print(0)].concat());
        assert_eq!(sets_left(&body), 1);
        // The parameter 0 has another value while its old one is on the stack.
        let mut body = vec![LocalGet(0), I64Const(7), LocalSet(0)];
        body.extend([print(0), print(0)].concat());
        body.extend([LocalSet(0), Block(e), LocalGet(1), I32WrapI64, BrIf(0), LocalGet(0), Call(0), End]);
        assert_eq!(sets_left(&body), 2);
    }

    /// Below the value that is stored in the locals 5 and 0, the old value of
    /// local 0 stays on the stack.
    #[test]
    fn a_value_below_a_stored_one_is_kept() {
        let mut body = vec![I::LocalGet(0), I::LocalSet(4)];
        body.extend(add(0, 1, 5));
        body.extend([[I::LocalGet(5), I::LocalSet(0)], print(4), print(5), print(0)].concat());
        sets_left(&body);
    }

    /// One of the locals 4 and 5 is read right after the other is set, so they
    /// have to stay two, although one is moved to the other.
    #[test]
    fn values_that_overlap_by_one_instruction_stay_apart() {
        use I::*;
        let e = Ty::Empty;
        // In a loop, whose next iteration gets the value of local 5 in local 4.
        let mut body = vec![LocalGet(0), LocalSet(4), Loop(e)];
        body.extend(add(4, -1, 5));
        body.extend([print(4), print(5), [LocalGet(5), LocalSet(4)]].concat());
        body.extend([LocalGet(5), I32WrapI64, BrIf(0), End]);
        body.extend(print(4));
        sets_left(&body);
        // The same the other way round: local 5 is read right after local 4 is set.
        // Without a block, the value would stay on the stack.
        let mut body = vec![LocalGet(0), LocalSet(4), Loop(e)];
        body.extend([Block(e), LocalGet(4), LocalSet(5), I32Const(1), BrIf(0), I64Const(7), Call(0), End]);
        body.extend(add(5, -1, 4));
        body.extend(print(5));
        body.extend([LocalGet(4), I32WrapI64, BrIf(0), End]);
        body.extend(print(4));
        sets_left(&body);
        // In two halves of an `if`, which both set local 4, one of them from local 5.
        let mut body = vec![LocalGet(0), LocalSet(4), I32Const(1), If(e)];
        body.extend(add(4, -1, 5));
        body.extend([print(4), print(5), [LocalGet(5), LocalSet(4)]].concat());
        body.push(Else);
        body.extend(print(4));
        body.push(End);
        body.extend(print(4));
        sets_left(&body);
        // Local 4 is only read where the branch goes.
        let mut body = vec![LocalGet(0), LocalSet(4), Block(e), Block(e)];
        body.extend(add(4, -1, 5));
        body.extend([I32Const(1), BrIf(0)]);
        body.extend([print(5), [LocalGet(5), LocalSet(4)]].concat());
        body.extend([Br(1), End]);
        body.extend(print(4));
        body.push(End);
        body.extend(print(4));
        sets_left(&body);
    }

    #[test]
    fn constants_are_shared_if_that_is_smaller() {
        let body = |c: i64, n: usize| encode(&vec![[I::I64Const(c), I::Call(0)]; n].concat());
        let compacted = |b: &[u8]| compact(b, PARAMS, &callees(), &mut []).unwrap();
        let count = |b: &[u8]| ops(b).iter().filter(|op| matches!(op, Op::I64Const { .. })).count();
        assert_eq!(count(&compacted(&body(TAG, 10))), 1);
        assert_eq!(count(&compacted(&body(TAG, 2))), 2);
        assert_eq!(count(&compacted(&body(1, 10))), 10);
        // Immediates to patch are left alone, and are found again.
        let b = body(TAG, 10);
        let at = b.windows(2).position(|w| w == [0x42, 0x80]).unwrap() + 1;
        let mut site = [Site { start: at, end: at + 6, value: Default::default() }];
        let got = compact(&b, PARAMS, &callees(), &mut site).unwrap();
        assert_eq!(count(&got), 2);
        assert_eq!(got[site[0].start - 1..site[0].end], b[at - 1..at + 6]);
    }
}
