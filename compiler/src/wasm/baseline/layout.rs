//! The baseline frame format: the contract between the baseline tier and
//! MIR (`docs/BASELINE.md` §2).
//!
//! Baseline keeps the whole JS frame in NightStack memory, so the state of
//! an activation at a bytecode boundary is exactly *the frame plus the
//! static operand depth at that pc*. A MIR exit writes this format and
//! resumes baseline; a MIR onramp reads it. Everything here is a function
//! of the script alone -- no slot depends on what a code generator decided
//! -- which is what lets independently compiled tiers agree on it.
//!
//! ```text
//! sp+0            callee
//! sp+8            this
//! sp+16+8i        actuals, i < max(argc, nargs)   (formals padded with undefined)
//! vp              = sp + 8*max(0, argc-nargs) if the script reads actuals past
//!                   its formals (arguments, rest, GetActualArg, mapped args), else sp
//! vp+16+8*nargs   site word                       (see `SiteWord`)
//! vp+L+8j         locals, j < nlocals             L = 24 + 8*nargs
//! vp+E            env chain                       (only with `has_env`)
//!   then          arguments object                (only with `has_args_obj`)
//!   then          new.target                      (only with `has_new_target`)
//! vp+R            rval                            R = E + 8*(slots above)
//! vp+R+8          resume number                   (int32 Value, see `ResumeNumbers`)
//! vp+R+16         onramp backoff                  (int32 Value, see `backoff`)
//! vp+O+8k         operand stack, k < depth(pc)    O = R + 24
//! ```
//!
//! The optional slots exist only where the script uses them: a slot
//! nothing reads would cost every entry a store (the
//! GC scans the whole frame, so each slot must hold a valid Value).

use std::collections::BTreeMap;

use crate::bytecode::{OpcodeVisitor, Script, TryNoteKind};
use crate::ids::Pc;
use crate::opcodes::JSOp;
use crate::region_shape::{SITE_WORD_ARGC_BITS, SITE_WORD_OFFSET_BITS, SITE_WORD_PC_BITS};

/// `argc` flag: enter the baseline body at the pc in the frame's resume
/// word instead of at its start. The frame is already complete.
/// (`0x8000_0000` stays reserved: it was the typed-entry selector.)
pub const ARGC_RESUME_BIT: u32 = 0x4000_0000;
/// `argc` flag: enter a MIR body at the onramp root of the loop header
/// named by the resume word, from a baseline frame.
pub const ARGC_ONRAMP_BIT: u32 = 0x2000_0000;
/// Every `argc` flag bit; the actual count is `argc & !ARGC_FLAGS`.
pub const ARGC_FLAGS: u32 = 0x8000_0000 | ARGC_RESUME_BIT | ARGC_ONRAMP_BIT;

/// The body result that says "deopted: resume baseline at the resume
/// word", returned only by a MIR body entered through an onramp (0 is
/// ok and 1 an exception, as for every body).
pub const ERR_DEOPT: u32 = 2;

/// The onramp backoff an exit leaves in the frame (`FrameLayout::backoff`):
/// loop-header visits baseline makes before it tries the onramp again.
pub const ONRAMP_BACKOFF: u32 = 32;
/// The backoff slot's payload: the countdown in the low bits, and above
/// `ONRAMP_LEVEL_SHIFT` how many onramp attempts in a row made no progress
/// (the countdown after such an attempt is `ONRAMP_BACKOFF << level`).
pub const ONRAMP_COUNT_MASK: u32 = 0xffff;
pub const ONRAMP_LEVEL_SHIFT: u32 = 16;
/// The most doublings: a wait of `ONRAMP_BACKOFF << 10` still fits the mask.
pub const ONRAMP_LEVEL_MAX: u32 = 10;

/// What a resume does once it reaches its pc.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ResumeMode {
    /// Continue executing at `pc`.
    Continue,
    /// An exception is pending: take `pc`'s exception landing.
    Throw,
}

/// Where a baseline body can be resumed: a pc and a mode.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ResumeWord {
    pub pc: Pc,
    pub mode: ResumeMode,
}

/// The resumes that a script's baseline body accepts, numbered from 1 in the
/// order in which they were added. A frame's resume slot holds such a number
/// while a resume is on its way, else [`ResumeNumbers::NONE`]. It is the
/// payload of an int32 Value, so the slot is always a valid GC root.
#[derive(Clone, Default, Debug)]
pub struct ResumeNumbers {
    words: Vec<ResumeWord>,
    numbers: BTreeMap<ResumeWord, u32>,
}

impl ResumeNumbers {
    pub const NONE: u32 = 0;

    pub fn add(&mut self, w: ResumeWord) {
        if !self.numbers.contains_key(&w) {
            self.words.push(w);
            self.numbers.insert(w, u32::try_from(self.words.len()).unwrap());
        }
    }

    pub fn get(&self, w: ResumeWord) -> Option<u32> {
        self.numbers.get(&w).copied()
    }

    /// The words in the order of their numbers.
    pub fn words(&self) -> &[ResumeWord] {
        &self.words
    }
}

/// What a frame is executing, for the runtime's walk of compiled frames
/// (`ForEachFrame` in `NightHooks.cpp`). A frame stores it before each call
/// that can run script, allocate or throw. Its slot's offset depends only on
/// `nargs` and `argc`, so the runtime can find it.
///
/// Encoded as a double Value below 2^52, so the GC ignores it: bit 0 is set,
/// bit 1 is set for a `Call`, and the fields follow, with the widths that
/// `NightRegionShape.h` defines. If the callee's offset or `argc` doesn't fit,
/// a `Call` is encoded as a `Leaf`. If the pc doesn't fit, the word is `NONE`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SiteWord {
    /// Calling a helper at `pc`, or throwing.
    Leaf { pc: Pc },
    /// Calling a compiled body at `pc`, or executing a callee inlined there,
    /// whose frame is at `vp + 8 * offset` and has `argc` actuals.
    Call { pc: Pc, offset: u32, argc: u32 },
}

impl SiteWord {
    /// The value that a frame's prologue stores.
    pub const NONE: u64 = 0;

    const PC_SHIFT: u32 = 2;
    pub const OFFSET_SHIFT: u32 = Self::PC_SHIFT + SITE_WORD_PC_BITS;
    pub const ARGC_SHIFT: u32 = Self::OFFSET_SHIFT + SITE_WORD_OFFSET_BITS;

    pub fn encode(self) -> u64 {
        let fits = |v: u32, bits: u32| v >> bits == 0;
        let leaf = |pc: Pc| 1 | u64::from(pc.get()) << Self::PC_SHIFT;
        match self {
            SiteWord::Leaf { pc } | SiteWord::Call { pc, .. } if !fits(pc.get(), SITE_WORD_PC_BITS) => Self::NONE,
            SiteWord::Call { pc, offset, argc }
                if fits(offset, SITE_WORD_OFFSET_BITS) && fits(argc, SITE_WORD_ARGC_BITS) =>
            {
                2 | leaf(pc) | u64::from(offset) << Self::OFFSET_SHIFT | u64::from(argc) << Self::ARGC_SHIFT
            }
            SiteWord::Leaf { pc } | SiteWord::Call { pc, .. } => leaf(pc),
        }
    }

    /// The position of `argc` in `word`, which was encoded with an `argc` of
    /// 0, for a count known only at run time. `None` if `word` isn't a `Call`.
    pub fn argc_shift(word: u64) -> Option<u32> {
        (word & 2 != 0).then_some(Self::ARGC_SHIFT)
    }
}

/// Byte offsets of a script's baseline frame. `sp`-relative offsets are
/// for callee, `this` and the actuals; everything else is `vp`-relative.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FrameLayout {
    pub nargs: u32,
    pub nlocals: u32,
    /// Whether `vp` is rebased past the actuals beyond the formals.
    pub rebase_vp: bool,
    /// Whether the frame has an environment slot (`needs_env`).
    pub has_env: bool,
    /// Whether the frame has an arguments-object slot (the bytecode's
    /// `Arguments`, or a mapped object the prologue makes).
    pub has_args_obj: bool,
    /// Whether the frame has a new.target slot (`uses_new_target`).
    pub has_new_target: bool,
}

impl FrameLayout {
    pub const CALLEE: u32 = 0;
    pub const THIS: u32 = 8;
    pub const ARGS: u32 = 16;
    /// Fixed slots after the locals: env, arguments object and new.target
    /// where the script uses them, then rval, resume
    /// word and onramp backoff, always.
    pub fn of(script: &Script) -> FrameLayout {
        FrameLayout {
            nargs: u32::from(script.nargs),
            nlocals: nlocals(script),
            rebase_vp: reads_actuals(script),
            has_env: super::codegen::needs_env(script),
            has_args_obj: crate::wasm::translate::uses_arguments(script) || script.has_mapped_args,
            has_new_target: crate::wasm::translate::uses_new_target(script),
        }
    }

    /// A layout with every optional slot (tests and hand-written MIR).
    pub fn full(nargs: u32, nlocals: u32) -> FrameLayout {
        FrameLayout {
            nargs,
            nlocals,
            rebase_vp: false,
            has_env: true,
            has_args_obj: true,
            has_new_target: true,
        }
    }

    /// `sp`-relative offset of actual `i`.
    pub fn arg(&self, i: u32) -> u32 {
        Self::ARGS + 8 * i
    }

    /// `vp`-relative offset of the site word (`SiteWord`).
    pub fn site(&self) -> u32 {
        Self::ARGS + 8 * self.nargs
    }

    /// `vp`-relative offset of the first local.
    pub fn local_base(&self) -> u32 {
        self.site() + 8
    }

    pub fn local(&self, j: u32) -> u32 {
        debug_assert!(j < self.nlocals);
        self.local_base() + 8 * j
    }

    /// Where the fixed slots start.
    pub fn fixed_base(&self) -> u32 {
        self.local_base() + 8 * self.nlocals
    }

    pub fn env(&self) -> u32 {
        debug_assert!(self.has_env, "a frame without an env slot");
        self.fixed_base()
    }

    pub fn args_obj(&self) -> u32 {
        debug_assert!(self.has_args_obj, "a frame without an arguments-object slot");
        self.fixed_base() + 8 * u32::from(self.has_env)
    }

    pub fn new_target(&self) -> u32 {
        debug_assert!(self.has_new_target, "a frame without a new.target slot");
        self.fixed_base() + 8 * (u32::from(self.has_env) + u32::from(self.has_args_obj))
    }

    pub fn rval(&self) -> u32 {
        self.fixed_base()
            + 8 * (u32::from(self.has_env) + u32::from(self.has_args_obj) + u32::from(self.has_new_target))
    }

    /// The optional fixed slots this frame has (env, arguments object,
    /// new.target), for code that initializes them all.
    pub fn optional_slots(&self) -> Vec<u32> {
        let mut v = vec![];
        if self.has_env {
            v.push(self.env());
        }
        if self.has_args_obj {
            v.push(self.args_obj());
        }
        if self.has_new_target {
            v.push(self.new_target());
        }
        v
    }

    pub fn resume(&self) -> u32 {
        self.rval() + 8
    }

    /// The onramp backoff: how many more loop-header visits baseline makes
    /// before it next tries a MIR onramp (`docs/BASELINE.md` §7). A MIR
    /// exit sets it, so baseline makes progress before re-entering.
    pub fn backoff(&self) -> u32 {
        self.rval() + 16
    }

    pub fn operand_base(&self) -> u32 {
        self.rval() + 24
    }

    /// `vp`-relative offset of operand-stack slot `k`.
    pub fn operand(&self, k: u32) -> u32 {
        self.operand_base() + 8 * k
    }

    /// Bytes from `vp` to the top of the frame at operand depth `depth`:
    /// what the published `top` is at a helper call.
    pub fn top(&self, depth: u32) -> u32 {
        self.operand(depth)
    }
}

/// Whether an exception raised at `pc` just leaves the function: no handler or
/// iterator close covers the pc, and the script is not a generator.
pub fn throw_returns(script: &Script, pc: Pc) -> bool {
    !script.is_generator_or_async
        && !script.try_notes.iter().any(|t| {
            !matches!(t.kind, TryNoteKind::Loop | TryNoteKind::ForOf | TryNoteKind::ForOfIterClose)
                && pc >= t.start
                && pc < t.start + t.length
        })
}

/// Whether the script reads actuals beyond its formals, so the variable
/// region must start above them (`vp` rebase). The same predicate as
/// `translate::uses_arguments`, `uses_actual_args` and mapped args, stated
/// once here for the frame contract.
pub fn reads_actuals(script: &Script) -> bool {
    script.has_mapped_args
        || script
            .parser()
            .opcodes()
            .any(|op| matches!(op, JSOp::Arguments | JSOp::Rest | JSOp::GetActualArg))
}

/// The number of local slots: one past the highest local any op names.
pub fn nlocals(script: &Script) -> u32 {
    struct Scan(u32);
    impl Scan {
        fn note(&mut self, n: u32) {
            self.0 = self.0.max(n + 1);
        }
    }
    impl OpcodeVisitor for Scan {
        fn get_local(&mut self, n: u32) {
            self.note(n);
        }
        fn set_local(&mut self, n: u32) {
            self.note(n);
        }
        fn init_lexical(&mut self, n: u32) {
            self.note(n);
        }
        fn check_lexical(&mut self, n: u32) {
            self.note(n);
        }
    }
    script.parser().visit(Scan(0)).0
}

/// One op as the depth pass sees it.
struct OpInfo {
    pc: Pc,
    op: JSOp,
    len: u32,
    nuses: u32,
    ndefs: u32,
    /// Branch targets (not the fall-through).
    targets: Vec<Pc>,
}

struct Collect {
    ops: Vec<OpInfo>,
}

impl Collect {
    fn cur(&mut self) -> &mut OpInfo {
        self.ops.last_mut().unwrap()
    }

    fn jump(&mut self, off: i32) {
        let t = self.cur().pc.branch(off);
        self.cur().targets.push(t);
    }
}

impl OpcodeVisitor for Collect {
    fn before_op(&mut self, pc: Pc, op: JSOp, nuses: usize, ndefs: usize) {
        self.ops.push(OpInfo {
            pc,
            op,
            len: op.len(),
            nuses: u32::try_from(nuses).unwrap(),
            ndefs: u32::try_from(ndefs).unwrap(),
            targets: vec![],
        });
    }
    fn goto_(&mut self, off: i32) {
        self.jump(off);
    }
    fn jump_if_false(&mut self, off: i32) {
        self.jump(off);
    }
    fn jump_if_true(&mut self, off: i32) {
        self.jump(off);
    }
    fn and_(&mut self, off: i32) {
        self.jump(off);
    }
    fn or_(&mut self, off: i32) {
        self.jump(off);
    }
    fn coalesce(&mut self, off: i32) {
        self.jump(off);
    }
    fn case_(&mut self, off: i32) {
        self.jump(off);
    }
    fn default_(&mut self, off: i32) {
        self.jump(off);
    }
    fn table_switch(&mut self, default_off: i32, _low: i32, _high: i32, offsets: &[Pc]) {
        self.jump(default_off);
        self.cur().targets.extend_from_slice(offsets);
    }
}

/// Whether control can continue to the next op (SpiderMonkey's
/// `BytecodeFallsThrough`; `Yield`/`Await` fall through, like a call).
fn falls_through(op: JSOp) -> bool {
    !matches!(
        op,
        JSOp::Goto
            | JSOp::Default
            | JSOp::Return
            | JSOp::RetRval
            | JSOp::FinalYieldRval
            | JSOp::Throw
            | JSOp::ThrowWithStack
            | JSOp::ThrowMsg
            | JSOp::ThrowSetConst
            | JSOp::TableSwitch
    )
}

/// Every op's successors, by pc: its branch targets, and the next pc if it
/// falls through. (Exception edges are not included.)
pub fn successors(script: &Script) -> BTreeMap<Pc, (JSOp, Vec<Pc>)> {
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    ops.into_iter()
        .map(|o| {
            let mut succs = o.targets;
            if falls_through(o.op) {
                succs.push(o.pc + o.len);
            }
            (o.pc, (o.op, succs))
        })
        .collect()
}

/// The calls of an iterator's `next` in `for-of` loops and spreads, each with
/// the pc after the read of the result's `value`:
/// `Call 0; CheckIsObj; Dup; GetProp done; JumpIfTrue; JumpTarget; GetProp
/// value`. The frontend emits `CheckIsObj` after a call with no arguments only
/// for the iteration protocol.
pub fn iter_steps(script: &Script) -> BTreeMap<Pc, Pc> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    ops.windows(7)
        .filter(|w| {
            // `Call`'s and `CallContent`'s only input besides the callee and
            // `this` are the arguments.
            matches!(w[0].op, Call | CallContent)
                && w[0].nuses == 2
                && w[1..].iter().map(|o| o.op).eq([CheckIsObj, Dup, GetProp, JumpIfTrue, JumpTarget, GetProp])
        })
        .map(|w| (w[0].pc, w[6].pc + w[6].len))
        .collect()
}

/// Of the calls in `iter_steps`, those after whose last step the result object is
/// popped without being used, each with the pc where control goes then.
pub fn iter_dones(script: &Script) -> BTreeMap<Pc, Pc> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let at: BTreeMap<Pc, usize> = ops.iter().enumerate().map(|(i, o)| (o.pc, i)).collect();
    let imm = |o: &OpInfo| script.bytecode[usize::try_from(o.pc.get()).unwrap() + 1];
    let pops = |target: Pc| {
        let Some(&i) = at.get(&target) else { return false };
        match &ops[i..] {
            [j, p, ..] if j.op == JumpTarget && matches!(p.op, Pop | PopN) => true,
            // A spread's array and index are under the result, and `next` and the
            // iterator under these.
            [j, a, b, p, ..] => {
                [j.op, a.op, b.op, p.op] == [JumpTarget, Pick, Pick, PopN] && [imm(a), imm(b), imm(p)] == [4, 4, 3]
            }
            _ => false,
        }
    };
    iter_steps(script)
        .into_keys()
        .filter_map(|pc| {
            let target = *ops[at[&pc] + 4].targets.first()?;
            pops(target).then_some((pc, target))
        })
        .collect()
}

/// A spread into an array, `[...x]`, `f(...x, y)` or the rest of an array pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Spread {
    /// Whether the spread begins a new array. Otherwise the array and the index of
    /// its next element are under the iterable.
    pub new_array: bool,
    /// The pc after it, with the array and the index on top of the stack.
    pub end: Pc,
}

/// The spreads that start with one of `iter_starts`, by the pc of that:
/// `<start>; Dup; GetProp next; Swap; NewArray 0; Zero` or `Pick 3; Pick 3` in place
/// of the last two, then the loop, whose exit pops all but the array and the index.
pub fn spreads(script: &Script) -> BTreeMap<Pc, Spread> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let at: BTreeMap<Pc, usize> = ops.iter().enumerate().map(|(i, o)| (o.pc, i)).collect();
    let imm = |o: &OpInfo| script.bytecode[usize::try_from(o.pc.get()).unwrap() + 1];
    let dones = iter_dones(script);
    iter_starts(script)
        .into_iter()
        .filter_map(|(start, end)| {
            let i = at[&end];
            let new_array = match ops.get(i..i + 5)? {
                [a, b, c, d, e] if [a.op, b.op, c.op, d.op, e.op] == [Dup, GetProp, Swap, NewArray, Zero] => true,
                [a, b, c, d, e] if [a.op, b.op, c.op, d.op, e.op] == [Dup, GetProp, Swap, Pick, Pick] => {
                    (imm(d) == 3 && imm(e) == 3).then_some(())?;
                    false
                }
                _ => return None,
            };
            let step = ops[i + 5..].iter().position(|o| !matches!(o.op, LoopHead | DupAt))?;
            let exit = at[dones.get(&ops[i + 5 + step].pc)?];
            let pop = &ops[exit + 3];
            (ops[exit + 1].op == Pick && pop.op == PopN).then_some((start, Spread { new_array, end: pop.pc + pop.len }))
        })
        .collect()
}

/// A call of an iterator's `next` in the destructuring of an array pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DestructuringStep {
    /// Where both the value and, at the end of the iteration, `undefined` go.
    pub end: Pc,
    /// How many operands of the assignment are above the iterator. At `end`, whether
    /// the iterator is done is under them.
    pub refs: usize,
}

/// The calls of `next` in array patterns, which are compiled to these ops:
/// ```text
/// Call 0, CheckIsObj, Dup, GetProp done, Dup, Unpick refs+2, JumpIfFalse else,
/// JumpTarget, Pop, Undefined, NopDestructuring, Goto end,
/// else: JumpTarget, GetProp value, end: JumpTarget
/// ```
pub fn destructuring_steps(script: &Script) -> BTreeMap<Pc, DestructuringStep> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let imm = |o: &OpInfo| usize::from(script.bytecode[usize::try_from(o.pc.get()).unwrap() + 1]);
    let shape = [
        CheckIsObj, Dup, GetProp, Dup, Unpick, JumpIfFalse, JumpTarget, Pop, Undefined, NopDestructuring, Goto,
        JumpTarget, GetProp, JumpTarget,
    ];
    ops.windows(shape.len() + 1)
        .filter(|w| {
            matches!(w[0].op, Call | CallContent)
                && w[0].nuses == 2
                && w[1..].iter().map(|o| o.op).eq(shape)
                && w[6].targets == [w[12].pc]
                && w[11].targets == [w[14].pc]
                && imm(&w[5]) >= 2
        })
        .map(|w| (w[0].pc, DestructuringStep { end: w[14].pc, refs: imm(&w[5]) - 2 }))
        .collect()
}

/// Where `for-of` loops and spreads start to evaluate `iterable[Symbol.iterator]()`,
/// with the iterable on top of the stack, each with the pc after it, where the
/// iterator is there instead: `Dup; Symbol; GetElem; Swap; CallIter 0; CheckIsObj`.
pub fn iter_starts(script: &Script) -> BTreeMap<Pc, Pc> {
    use JSOp::*;
    /// `JS::SymbolCode::iterator`.
    const SYMBOL_ITERATOR: u8 = 1;
    let symbol_at = |pc: Pc| script.bytecode[usize::try_from(pc.get()).unwrap() + 1];
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    ops.windows(6)
        .filter(|w| {
            matches!(w[4].op, CallIter | CallContentIter)
                && w[4].nuses == 2
                && w.iter().map(|o| o.op).eq([Dup, Symbol, GetElem, Swap, w[4].op, CheckIsObj])
                && symbol_at(w[1].pc) == SYMBOL_ITERATOR
        })
        .map(|w| (w[0].pc, w[5].pc + w[5].len))
        .collect()
}

/// The `In` ops of `if (k in O)` whose block next reads `O[k]`, each with the pc
/// of that read. `k` and `O` are locals or formals, and only reads of others and
/// constants are in between, so nothing can change them or the element.
pub fn in_elems(script: &Script) -> BTreeMap<Pc, Pc> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let bytes = |o: &OpInfo| {
        let pc = usize::try_from(o.pc.get()).unwrap();
        &script.bytecode[pc..pc + usize::try_from(o.len).unwrap()]
    };
    let slot = |o: &OpInfo| matches!(o.op, GetLocal | GetArg | GetFrameArg);
    let read = |w: &[OpInfo]| {
        let [k, o, i, jump, body, rest @ ..] = w else { return None };
        if !slot(k) || !slot(o) || i.op != In || jump.op != JumpIfFalse || body.op != JumpTarget {
            return None;
        }
        if ops.iter().any(|x| x.targets.contains(&body.pc)) {
            return None;
        }
        let e = rest.iter().position(|x| !slot(x) && !matches!(x.op, Undefined | Null | Zero | One | Int8))?;
        let same = |n: usize, x: &OpInfo| e >= n && bytes(&rest[e - n]) == bytes(x);
        (rest[e].op == GetElem && same(2, o) && same(1, k)).then_some((i.pc, rest[e].pc))
    };
    (0..ops.len()).filter_map(|i| read(&ops[i..])).collect()
}

/// The reads of `pair[0]` and `pair[1]` after `done = f(iter, pair)`, the call at
/// `call`, for a local `pair`: the pcs of the `GetElem`s with each index. Only
/// branches on `done` and other reads are in between, so the elements are as the
/// call left them, and control reaches the reads only from the call.
pub fn entry_reads(script: &Script, call: Pc) -> Option<[Vec<Pc>; 2]> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let bytes = |o: &OpInfo| {
        let pc = usize::try_from(o.pc.get()).unwrap();
        &script.bytecode[pc..pc + usize::try_from(o.len).unwrap()]
    };
    let at = ops.iter().position(|o| o.pc == call)?;
    let pair = ops[..at].last().filter(|o| o.op == GetLocal)?;
    let quiet = |o: &OpInfo| {
        matches!(o.op, SetLocal | GetLocal | Pop | JumpIfFalse | JumpIfTrue | JumpTarget | Zero | One | GetElem)
            && !(o.op == SetLocal && bytes(o)[1..] == bytes(pair)[1..])
    };
    // Up to the first other op or edge from elsewhere. A `Goto` is the loop's
    // exit.
    let end = (at + 1..ops.len())
        .find(|&i| {
            let from_elsewhere = |o: &OpInfo| o.targets.contains(&ops[i].pc) && (o.pc < call || o.pc >= ops[i].pc);
            !(quiet(&ops[i]) || ops[i].op == Goto) || ops.iter().any(from_elsewhere)
        })
        .unwrap_or(ops.len());
    let mut out = [vec![], vec![]];
    for w in ops[at + 1..end].windows(3) {
        if w[0].op == GetLocal && bytes(&w[0]) == bytes(pair) && w[2].op == GetElem {
            match w[1].op {
                Zero => out[0].push(w[2].pc),
                One => out[1].push(w[2].pc),
                _ => {}
            }
        }
    }
    out.iter().any(|v| !v.is_empty()).then_some(out)
}

/// The locals that a generator or async function clears when it leaves their scope:
/// `Uninitialized; InitLexical ...; Pop; PopLexicalEnv` (or `DebugLeaveLexicalEnv`).
pub fn cleared_locals(script: &Script) -> std::collections::BTreeSet<u32> {
    use JSOp::*;
    let mut out = std::collections::BTreeSet::new();
    if !script.is_generator_or_async {
        return out;
    }
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    for (i, _) in ops.iter().enumerate().filter(|(_, o)| o.op == Uninitialized) {
        let end = i + 1 + ops[i + 1..].iter().take_while(|o| o.op == InitLexical).count();
        let rest: Vec<JSOp> = ops[end..].iter().take(2).map(|o| o.op).collect();
        if matches!(rest[..], [Pop, PopLexicalEnv | DebugLeaveLexicalEnv]) {
            out.extend(ops[i + 1..end].iter().map(|o| {
                let mut p = script.parser();
                p.advance(usize::try_from(o.pc.get()).unwrap() + 1).expect("op in range");
                p.next_uint24().unwrap()
            }));
        }
    }
    out
}

/// The `GetElem`s with a variable index whose value the ops that follow in the
/// block first test in a way that tells `undefined` apart: compare it with that,
/// branch on it or take its type, also after storing it in locals. Such code
/// often reads past the end of an array on purpose. So does `a[i] |= x`, which can
/// fill an array that starts empty.
pub fn tested_elems(script: &Script) -> std::collections::BTreeSet<Pc> {
    use JSOp::*;
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let targets: std::collections::BTreeSet<Pc> = ops.iter().flat_map(|o| o.targets.iter().copied()).collect();
    let bytes = |o: &OpInfo| {
        let pc = usize::try_from(o.pc.get()).unwrap();
        &script.bytecode[pc + 1..pc + usize::try_from(o.len).unwrap()]
    };
    let is_tested = |at: usize| {
        #[derive(Clone, Copy, PartialEq)]
        enum Operand {
            Element,
            Undefined,
            Null,
            Other,
        }
        let mut stack = vec![Operand::Element];
        // The locals that hold the element.
        let mut locals: Vec<&[u8]> = vec![];
        for o in ops[at + 1..].iter().take(16) {
            if targets.contains(&o.pc) {
                return false;
            }
            match o.op {
                Undefined => stack.push(Operand::Undefined),
                Null => stack.push(Operand::Null),
                True | False | Zero | One | Int8 | Uint16 | Uint24 | Int32 | Double | String | GetArg => {
                    stack.push(Operand::Other);
                }
                GetLocal if locals.contains(&bytes(o)) => stack.push(Operand::Element),
                GetLocal => stack.push(Operand::Other),
                Dup => {
                    let Some(&top) = stack.last() else { return false };
                    stack.push(top);
                }
                Pop => {
                    stack.pop();
                }
                SetLocal | InitLexical => {
                    let Some(&top) = stack.last() else { return false };
                    locals.retain(|l| *l != bytes(o));
                    if top == Operand::Element {
                        locals.push(bytes(o));
                    }
                }
                StrictEq | StrictNe | Eq | Ne => {
                    let (Some(b), Some(a)) = (stack.pop(), stack.pop()) else { return false };
                    let other = match (a, b) {
                        (Operand::Element, x) | (x, Operand::Element) => x,
                        _ => {
                            stack.push(Operand::Other);
                            continue;
                        }
                    };
                    let loose = matches!(o.op, Eq | Ne);
                    return other == Operand::Undefined || (loose && other == Operand::Null);
                }
                Typeof | TypeofExpr | TypeofEq | Not | IsNullOrUndefined | JumpIfFalse | JumpIfTrue | And | Or
                | Coalesce => return stack.last() == Some(&Operand::Element),
                _ => return false,
            }
        }
        false
    };
    // Whether the element is the left operand of a `|` whose result is stored.
    let is_or_assigned = |at: usize| {
        if ops[at - 1].op != Dup2 {
            return false;
        }
        // The number of operands from the element on.
        let mut n = 1;
        for (k, o) in ops.iter().enumerate().skip(at + 1).take(40) {
            if targets.contains(&o.pc) || !o.targets.is_empty() {
                return false;
            }
            if o.nuses >= n {
                let mut next = ops[k + 1..].iter().filter(|o| o.op != NopIsAssignOp);
                let stored = next.next().is_some_and(|o| matches!(o.op, SetElem | StrictSetElem));
                return o.op == BitOr && n == 2 && stored;
            }
            n = n - o.nuses + o.ndefs;
        }
        false
    };
    let is_constant = |op| matches!(op, Zero | One | Int8 | Uint16 | Uint24 | Int32 | String);
    (1..ops.len())
        .filter(|&i| ops[i].op == GetElem && !is_constant(ops[i - 1].op) && (is_tested(i) || is_or_assigned(i)))
        .map(|i| ops[i].pc)
        .collect()
}

/// The pcs that start a basic block: pc 0, every branch target, every
/// catch/finally handler, the fall-through of every op that branches, and the
/// ends of iterator steps (`iter_steps`) and starts (`iter_starts`). Computed
/// over all ops, reachable or not.
pub fn leaders(script: &Script) -> std::collections::BTreeSet<Pc> {
    let ops = script.parser().visit(Collect { ops: vec![] }).ops;
    let mut out = std::collections::BTreeSet::new();
    out.insert(Pc::new(0));
    for o in &ops {
        out.extend(o.targets.iter().copied());
        if !o.targets.is_empty() && falls_through(o.op) {
            out.insert(o.pc + o.len);
        }
    }
    for n in &script.try_notes {
        if matches!(n.kind, TryNoteKind::Catch | TryNoteKind::Finally) {
            out.insert(n.start + n.length);
        }
    }
    out.extend(iter_steps(script).into_values());
    out.extend(iter_starts(script).into_values());
    out.extend(spreads(script).into_values().map(|s| s.end));
    out
}

/// The static operand-stack depth at every reachable pc, computed the way
/// SpiderMonkey's own `BytecodeParser::parse` does (`vm/BytecodeUtil.cpp`):
/// forward from pc 0, with the depth *before* each op.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StackDepths {
    at: BTreeMap<Pc, u32>,
    /// The deepest the operand stack gets, including mid-op (after an op's
    /// inputs are popped and its outputs pushed).
    pub max: u32,
}

impl StackDepths {
    pub fn compute(script: &Script) -> Result<StackDepths, String> {
        let ops = script.parser().visit(Collect { ops: vec![] }).ops;
        let index: BTreeMap<Pc, usize> = ops.iter().enumerate().map(|(i, o)| (o.pc, i)).collect();
        let mut at: BTreeMap<Pc, u32> = BTreeMap::new();
        let mut max = 0u32;
        let mut work = vec![(Pc::new(0), 0u32)];
        let record =
            |at: &mut BTreeMap<Pc, u32>, work: &mut Vec<(Pc, u32)>, pc: Pc, d: u32| match at
                .get(&pc)
            {
                Some(&old) if old != d => Err(format!("stack depth at {pc} is both {old} and {d}")),
                Some(_) => Ok(()),
                None => {
                    at.insert(pc, d);
                    work.push((pc, d));
                    Ok(())
                }
            };
        at.insert(Pc::new(0), 0);
        while let Some((pc, d)) = work.pop() {
            let Some(&i) = index.get(&pc) else {
                return Err(format!("control reaches {pc}, which is not an op boundary"));
            };
            let o = &ops[i];
            if o.nuses > d {
                return Err(format!(
                    "{:?} at {pc} pops {} with depth {d}",
                    o.op, o.nuses
                ));
            }
            let after = d - o.nuses + o.ndefs;
            max = max.max(d).max(after);
            if o.op == JSOp::Try {
                // The handler of a try note starting just past this `Try`
                // is reached at the try's depth; a finally's with three more
                // values (exception or resume index, exception stack,
                // throwing flag).
                for n in &script.try_notes {
                    if n.start == o.pc + o.len {
                        let handler = n.start + n.length;
                        match n.kind {
                            TryNoteKind::Catch => record(&mut at, &mut work, handler, after)?,
                            TryNoteKind::Finally => {
                                max = max.max(after + 3);
                                record(&mut at, &mut work, handler, after + 3)?
                            }
                            _ => {}
                        }
                    }
                }
            }
            for &t in &o.targets {
                // `Case` does not push the switch value back when it
                // branches.
                let td = if o.op == JSOp::Case { after - 1 } else { after };
                record(&mut at, &mut work, t, td)?;
            }
            if falls_through(o.op) {
                let next = o.pc + o.len;
                if index.contains_key(&next) {
                    record(&mut at, &mut work, next, after)?;
                }
            }
        }
        Ok(StackDepths { at, max })
    }

    /// Cross-check against the try notes: SpiderMonkey records each
    /// note's operand depth, and a catch handler is entered at exactly
    /// that depth, a finally handler three deeper. A mismatch means this
    /// pass and the engine disagree about the frame, which would make
    /// every resume at or past the handler wrong.
    pub fn check_try_notes(&self, script: &Script) -> Result<(), String> {
        for n in &script.try_notes {
            let extra = match n.kind {
                TryNoteKind::Catch => 0,
                TryNoteKind::Finally => 3,
                _ => continue,
            };
            let handler = n.start + n.length;
            if let Some(d) = self.at(handler) {
                if d != n.stack_depth + extra {
                    return Err(format!(
                        "handler {handler} of a {:?} note is at depth {d}, the note says {}",
                        n.kind,
                        n.stack_depth + extra
                    ));
                }
            }
        }
        Ok(())
    }

    /// The depth before the op at `pc`, or `None` if `pc` is unreachable.
    pub fn at(&self, pc: Pc) -> Option<u32> {
        self.at.get(&pc).copied()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bytecode::TryNote;

    fn op(o: JSOp) -> u8 {
        o as u16 as u8
    }

    fn script(bytecode: Vec<u8>, nargs: u16) -> Script {
        Script {
            bytecode,
            addr: 0,
            gcthings: Vec::new(),
            resume_offsets: Vec::new(),
            try_notes: Vec::new(),
            scope_notes: Vec::new(),
            body_scope: None,
            nargs,
            is_generator_or_async: false,
            is_class_ctor: false,
            strict: true,
            has_mapped_args: false,
            pos: None,
        }
    }

    /// A number stays the same when more words are added: callers compiled
    /// earlier write it into the frame.
    #[test]
    fn resume_numbers_are_stable() {
        let w = |pc, mode| ResumeWord { pc: Pc::new(pc), mode };
        let (a, b, c) = (w(17, ResumeMode::Continue), w(17, ResumeMode::Throw), w(3, ResumeMode::Continue));
        let mut n = ResumeNumbers::default();
        n.add(a);
        n.add(b);
        n.add(a);
        n.add(c);
        assert_eq!([a, b, c].map(|w| n.get(w)), [Some(1), Some(2), Some(3)]);
        assert_eq!(n.words(), [a, b, c]);
        assert_eq!(n.get(w(3, ResumeMode::Throw)), None);
        assert_eq!(ARGC_FLAGS & 0xffff, 0);
    }

    #[test]
    fn layout_offsets() {
        // function f(a, b) { let x, y; ... }: locals 0 and 1.
        let code = vec![
            op(JSOp::Zero),
            op(JSOp::SetLocal),
            1,
            0,
            0,
            op(JSOp::Pop),
            op(JSOp::RetRval),
        ];
        let s = script(code, 2);
        let l = FrameLayout::of(&s);
        assert_eq!(l.nlocals, 2);
        assert!(!l.rebase_vp);
        assert_eq!(l.arg(1), 24);
        assert_eq!(l.site(), 32);
        assert_eq!(l.local_base(), 40);
        assert_eq!(l.local(1), 48);
        assert!(!l.has_env && !l.has_args_obj && !l.has_new_target);
        assert_eq!(l.rval(), 56);
        assert_eq!(l.resume(), 64);
        assert_eq!(l.backoff(), 72);
        assert_eq!(l.operand_base(), 80);
        assert_eq!(l.operand(2), 96);
        let f = FrameLayout::full(2, 2);
        assert_eq!(f.env(), 56);
        assert_eq!(f.args_obj(), 64);
        assert_eq!(f.new_target(), 72);
        assert_eq!(f.rval(), 80);
        assert_eq!(f.operand_base(), 104);
    }

    #[test]
    fn site_word_encoding() {
        let max = |bits: u32| (1 << bits) - 1;
        let pc = Pc::new(max(SITE_WORD_PC_BITS));
        let (offset, argc) = (max(SITE_WORD_OFFSET_BITS), max(SITE_WORD_ARGC_BITS));
        assert_eq!(SiteWord::Leaf { pc: Pc::new(5) }.encode(), 0b10101);
        assert_eq!(
            SiteWord::Call { pc: Pc::new(5), offset: 3, argc: 2 }.encode(),
            0b10111 | 3 << SiteWord::OFFSET_SHIFT | 2 << SiteWord::ARGC_SHIFT
        );
        // The largest word is still a double that isn't a boxed pointer.
        assert!(SiteWord::Call { pc, offset, argc }.encode() < 1 << 52);
        let leaf = SiteWord::Leaf { pc }.encode();
        assert_eq!(SiteWord::Call { pc, offset: offset + 1, argc }.encode(), leaf);
        assert_eq!(SiteWord::Call { pc, offset, argc: argc + 1 }.encode(), leaf);
        assert_eq!(SiteWord::Leaf { pc: Pc::new(pc.get() + 1) }.encode(), SiteWord::NONE);
        let word = SiteWord::Call { pc, offset, argc: 0 }.encode();
        assert_eq!(
            word | u64::from(argc) << SiteWord::argc_shift(word).unwrap(),
            SiteWord::Call { pc, offset, argc }.encode()
        );
        assert_eq!(SiteWord::argc_shift(leaf), None);
        assert_eq!(SiteWord::argc_shift(SiteWord::NONE), None);
    }

    #[test]
    fn reads_actuals_rebases_vp() {
        let s = script(vec![op(JSOp::Arguments), op(JSOp::Return)], 0);
        assert!(FrameLayout::of(&s).rebase_vp);
    }

    #[test]
    fn depths_straight_line_and_branches() {
        // @0 One; @1 JumpIfFalse +8 (-> @9); @6 Int8 42; @8 Return;
        // @9 Int8 99; @11 Return
        let code = vec![
            op(JSOp::One),
            op(JSOp::JumpIfFalse),
            8,
            0,
            0,
            0,
            op(JSOp::Int8),
            42,
            op(JSOp::Return),
            op(JSOp::Int8),
            99,
            op(JSOp::Return),
        ];
        let d = StackDepths::compute(&script(code, 0)).unwrap();
        let got: Vec<(u32, u32)> = d.at.iter().map(|(p, &d)| (p.get(), d)).collect();
        assert_eq!(got, [(0, 0), (1, 1), (6, 0), (8, 1), (9, 0), (11, 1)]);
        assert_eq!(d.max, 1);
    }

    #[test]
    fn depths_at_catch_and_finally_handlers() {
        // Catch: @0 Try; @1 Zero; @2 Throw; @3 Nop; @4 Exception; @5 Return.
        let code = vec![
            op(JSOp::Try),
            op(JSOp::Zero),
            op(JSOp::Throw),
            op(JSOp::Nop),
            op(JSOp::Exception),
            op(JSOp::Return),
        ];
        let mut s = script(code, 0);
        s.try_notes = vec![TryNote {
            kind: TryNoteKind::Catch,
            stack_depth: 0,
            start: Pc::new(1),
            length: 3,
        }];
        let d = StackDepths::compute(&s).unwrap();
        // The handler's depth is the try note's recorded depth.
        assert_eq!(d.at(Pc::new(4)), Some(s.try_notes[0].stack_depth));
        d.check_try_notes(&s).unwrap();
        let mut wrong = s.try_notes.clone();
        wrong[0].stack_depth = 1;
        let mut s2 = script(s.bytecode.clone(), 0);
        s2.try_notes = wrong;
        assert!(d
            .check_try_notes(&s2)
            .unwrap_err()
            .contains("the note says 1"));
        assert_eq!(
            d.at(Pc::new(3)),
            None,
            "the padding after a throw is unreachable"
        );

        // Finally, entered with [exception, stack, throwing] on top.
        let code = vec![
            op(JSOp::Try),
            op(JSOp::Zero),
            op(JSOp::Throw),
            op(JSOp::Nop),
            op(JSOp::PopN),
            3,
            0,
            op(JSOp::RetRval),
        ];
        let mut s = script(code, 0);
        s.try_notes = vec![TryNote {
            kind: TryNoteKind::Finally,
            stack_depth: 0,
            start: Pc::new(1),
            length: 3,
        }];
        let d = StackDepths::compute(&s).unwrap();
        assert_eq!(d.at(Pc::new(4)), Some(3));
        d.check_try_notes(&s).unwrap();
        assert_eq!(d.max, 3);
    }

    #[test]
    fn depths_case_pops_on_branch() {
        // switch-style: @0 Zero; @1 Zero; @2 Case +6 (-> @8); @7 Pop... the
        // fall-through keeps the switch value, the branch does not.
        // @0 Zero; @1 One; @2 Case +7 (-> @9); @7 Pop; @8 RetRval; @9 RetRval
        let code = vec![
            op(JSOp::Zero),
            op(JSOp::One),
            op(JSOp::Case),
            7,
            0,
            0,
            0,
            op(JSOp::Pop),
            op(JSOp::RetRval),
            op(JSOp::RetRval),
        ];
        let d = StackDepths::compute(&script(code, 0)).unwrap();
        assert_eq!(d.at(Pc::new(7)), Some(1));
        assert_eq!(d.at(Pc::new(9)), Some(0));
    }

    #[test]
    fn depths_reject_inconsistent_merges() {
        // @0 One; @1 JumpIfTrue +6 (-> @7); @6 Zero; @7 RetRval: @7 is
        // reached at depth 0 by the branch and 1 by the fall-through.
        let code = vec![
            op(JSOp::One),
            op(JSOp::JumpIfTrue),
            6,
            0,
            0,
            0,
            op(JSOp::Zero),
            op(JSOp::RetRval),
        ];
        let e = StackDepths::compute(&script(code, 0)).unwrap_err();
        assert!(e.contains("both"), "{e}");
    }
}

/// Backward liveness of the frame slots before the operand stack: `this`
/// (always live: the caller's frame), formals, locals and rval, per pc.
/// One past the highest local slot any op names (`GetLocal`, `SetLocal`,
/// `InitLexical`): the local count `frame_liveness` needs.
pub fn local_count(script: &Script) -> u32 {
    let mut n = 0;
    for (&pc, (op, _)) in &successors(script) {
        if matches!(op, JSOp::GetLocal | JSOp::SetLocal | JSOp::InitLexical) {
            let mut p = script.parser();
            p.advance(usize::try_from(pc.get()).unwrap() + 1).expect("op in range");
            n = n.max(p.next_uint24().unwrap() + 1);
        }
    }
    n
}

pub fn frame_liveness(script: &Script, nargs: u32, nlocals: u32) -> BTreeMap<Pc, Vec<bool>> {
    let n = (2 + nargs + nlocals) as usize;
    let rval = n - 1;
    let succs = successors(script);
    // Each op's (uses, defs) over slot indices.
    let effect = |pc: Pc, op: JSOp| -> (Option<usize>, Option<usize>) {
        let mut p = script.parser();
        p.advance(usize::try_from(pc.get()).unwrap() + 1)
            .expect("op in range");
        match op {
            JSOp::GetLocal => (
                Some(1 + nargs as usize + p.next_uint24().unwrap() as usize),
                None,
            ),
            JSOp::SetLocal | JSOp::InitLexical => (
                None,
                Some(1 + nargs as usize + p.next_uint24().unwrap() as usize),
            ),
            JSOp::GetArg | JSOp::GetFrameArg => (Some(1 + usize::from(p.next_uint16().unwrap())), None),
            JSOp::SetArg => (None, Some(1 + usize::from(p.next_uint16().unwrap()))),
            JSOp::GetRval | JSOp::RetRval | JSOp::CheckReturn | JSOp::FinalYieldRval => (Some(rval), None),
            JSOp::SetRval => (None, Some(rval)),
            _ => (None, None),
        }
    };
    // Exception edges: an op a catch or finally covers may throw to its
    // handler, which baseline, resumed by an exit, can reach with the
    // frame as the exit wrote it.
    let handlers: Vec<(Pc, u32, Pc)> = script
        .try_notes
        .iter()
        .filter(|t| matches!(t.kind, crate::bytecode::TryNoteKind::Catch | crate::bytecode::TryNoteKind::Finally))
        .map(|t| (t.start, t.length, t.start + t.length))
        .collect();
    let mut live: BTreeMap<Pc, Vec<bool>> = succs.keys().map(|&pc| (pc, vec![false; n])).collect();
    let pcs: Vec<Pc> = succs.keys().copied().rev().collect();
    let mut changed = true;
    while changed {
        changed = false;
        for &pc in &pcs {
            let (op, ss) = &succs[&pc];
            let mut l = vec![false; n];
            let exc = handlers
                .iter()
                .filter(|&&(start, len, _)| pc >= start && pc < start + len)
                .map(|&(_, _, h)| h);
            for s in ss.iter().copied().chain(exc).collect::<Vec<_>>().iter() {
                if let Some(ls) = live.get(s) {
                    for (a, b) in l.iter_mut().zip(ls) {
                        *a |= *b;
                    }
                }
            }
            let (u, d) = effect(pc, *op);
            if let Some(d) = d.filter(|&d| d < n) {
                l[d] = false;
            }
            if let Some(u) = u.filter(|&u| u < n) {
                l[u] = true;
            }
            // These read actuals, the first of which are in the formals' slots.
            if matches!(op, JSOp::Arguments | JSOp::GetActualArg | JSOp::Rest) {
                l[1..=nargs as usize].fill(true);
            }
            l[0] = true;
            if live[&pc] != l {
                live.insert(pc, l);
                changed = true;
            }
        }
    }
    live
}
