//! irregexp-bytecode -> Wasm translator.
//!
//! Translates one irregexp bytecode program (the interpreter isa in
//! `js/src/irregexp/imported/regexp-bytecodes.h`, whose encoding depends on the
//! engine version and is decoded in `ff147.rs` and `ff153.rs`) into a standalone Wasm
//! function equivalent to one `RawMatch<Char>` activation: single-match,
//! against a flat subject already resident in linear memory. The engine-side
//! global-match loop, string flattening, and interrupt handling stay in C++.
//!
//! Execution-model mapping:
//! - bytecode pc        -> CFG blocks (labels are absolute byte offsets)
//! - current / current_char / registers / backtrack sp / backtrack count
//!                      -> SSA state threaded as blockparams on every label
//! - backtrack stack    -> caller-provided i32 buffer in linear memory; the
//!   values PUSH_BT pushes are *dense label ids* (not byte offsets); POP_BT
//!   branches to a Select (br_table) dispatcher over those ids. PUSH_CP /
//!   PUSH_REGISTER values pass through untouched, so stack-pointer
//!   save/restore via registers is oblivious to the substitution.
//!
//! Fallback contract: any construct we cannot translate returns Err (the
//! regex is simply dropped from the AOT table), and the compiled matcher
//! returns retry (-2) on backtrack-budget or stack exhaustion so the caller
//! reruns the match in the bytecode interpreter. Never a miscompile.
//!
//! ABI (all i32, single i32 result; see the night runtime's RegexFn):
//!   (input_ptr, input_len_chars, start_pos, output_regs_ptr,
//!    bt_stack_base, bt_stack_capacity_elems) -> status
//! status: 0 = failure (no match), 1 = success (output regs filled),
//! -2 = retry (rerun in the interpreter).

#[cfg(feature = "ff147")]
#[path = "regex/ff147.rs"]
mod format;
#[cfg(feature = "ff153")]
#[path = "regex/ff153.rs"]
mod format;
mod insn;

use crate::constants::{BT_BUDGET, MAX_BT_LABELS, MAX_BYTECODE_LEN};
use insn::{Bound, CharClass, Masked, Op, SkipMasked, SkipMasked3, SkipTest};
use std::collections::HashMap;

use waffle::{
    Block, BlockTarget, Func, FunctionBody, Memory, MemoryArg, Module, Operator, Signature,
    Terminator, Type, Value, ValueDef,
};

pub const REGEX_STATUS_FAILURE: u32 = 0;
pub const REGEX_STATUS_SUCCESS: u32 = 1;
pub const REGEX_STATUS_RETRY: u32 = 0xFFFF_FFFE; // -2

const MAX_REGISTERS: u32 = 128;

pub struct RegexTranslateInput<'a> {
    pub bytecode: &'a [u8],
    /// Two-byte (UC16) subject variant.
    pub wide: bool,
    /// Total register file size (RegExpShared::getMaxRegisters()).
    pub total_regs: u32,
    /// Output register count = 2 * pairCount (whole match + captures).
    pub output_regs: u32,
}

struct Insn {
    op: Op,
    off: usize,
}

/// State vector layout: [current, current_char, sp, bt_count, reg0..regN-1].
struct Ctx {
    body: FunctionBody,
    cur: Block,
    mem: Memory,
    wide: bool,
    nregs: u32,
    output_regs: u32,
    ci_helper: Option<Func>,
    // Immutable entry params.
    input: Value,
    len: Value,
    start: Value,
    out_ptr: Value,
    bt_base: Value,
    bt_cap: Value,
    // Current SSA state.
    st: Vec<Value>,
    // Leader blocks (offset -> block); each has 4 + nregs i32 params.
    blocks: HashMap<u32, Block>,
    // The offsets the dispatcher can branch to (PUSH_BT targets and, with
    // `route_back`, those of backward jumps) -> dense id, and the reverse.
    bt_ids: HashMap<u32, u32>,
    bt_targets: Vec<u32>,
    // Whether the entry and backward jumps go through the dispatcher. It then
    // dominates all other blocks and every loop goes through it, so the body is
    // reducible. waffle would otherwise make it so by duplicating blocks, which
    // can exceed the size limit of a Wasm function.
    route_back: bool,
    // The offset of the instruction being translated.
    off: u32,
    // Dispatcher, created lazily: (block, id param, state params).
    dispatch: Option<(Block, Value, Vec<Value>)>,
    retry_blk: Option<Block>,
}

impl Ctx {
    // ---- value construction ------------------------------------------

    fn i32c(&mut self, value: u32) -> Value {
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Const { value },
            Default::default(),
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn i64c(&mut self, value: u64) -> Value {
        let ty = self.body.single_type_list(Type::I64);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I64Const { value },
            Default::default(),
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn unop(&mut self, op: Operator, a: Value, ty: Type) -> Value {
        let args = self.body.arg_pool.single(a);
        let tys = self.body.single_type_list(ty);
        let v = self.body.add_value(ValueDef::Operator(op, args, tys));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn binop(&mut self, op: Operator, a: Value, b: Value, ty: Type) -> Value {
        let args = self.body.arg_pool.double(a, b);
        let tys = self.body.single_type_list(ty);
        let v = self.body.add_value(ValueDef::Operator(op, args, tys));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn add(&mut self, a: Value, b: Value) -> Value {
        self.binop(Operator::I32Add, a, b, Type::I32)
    }

    fn addk(&mut self, a: Value, k: i32) -> Value {
        if k == 0 {
            return a;
        }
        let kv = self.i32c(k as u32);
        self.add(a, kv)
    }

    /// Out-of-bounds test for an `n`-char span starting at `pos`:
    /// `pos + n > len || pos < 0` (signed), returning the combined flag.
    fn oob_span(&mut self, pos: Value, n: i32) -> Value {
        let posn = self.addk(pos, n);
        let over = self.binop(Operator::I32GtS, posn, self.len, Type::I32);
        let z = self.i32c(0);
        let neg = self.binop(Operator::I32LtS, pos, z, Type::I32);
        self.binop(Operator::I32Or, over, neg, Type::I32)
    }

    fn call_i32(&mut self, func: Func, args: &[Value]) -> Value {
        let arg_list = self.body.arg_pool.from_iter(args.iter().copied());
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::Call {
                function_index: func,
            },
            arg_list,
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn mem_arg(&self, align: u32, offset: u32) -> MemoryArg {
        MemoryArg {
            align,
            offset,
            memory: self.mem,
        }
    }

    fn load_i32(&mut self, addr: Value, offset: u32) -> Value {
        let args = self.body.arg_pool.single(addr);
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Load {
                memory: self.mem_arg(2, offset),
            },
            args,
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn store_i32(&mut self, addr: Value, offset: u32, value: Value) {
        let args = self.body.arg_pool.double(addr, value);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Store {
                memory: self.mem_arg(2, offset),
            },
            args,
            Default::default(),
        ));
        self.body.append_to_block(self.cur, v);
    }

    fn load8(&mut self, addr: Value) -> Value {
        let args = self.body.arg_pool.single(addr);
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Load8U {
                memory: self.mem_arg(0, 0),
            },
            args,
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn load16(&mut self, addr: Value) -> Value {
        let args = self.body.arg_pool.single(addr);
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Load16U {
                memory: self.mem_arg(0, 0),
            },
            args,
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    fn load32_raw(&mut self, addr: Value) -> Value {
        let args = self.body.arg_pool.single(addr);
        let ty = self.body.single_type_list(Type::I32);
        let v = self.body.add_value(ValueDef::Operator(
            Operator::I32Load {
                memory: self.mem_arg(0, 0),
            },
            args,
            ty,
        ));
        self.body.append_to_block(self.cur, v);
        v
    }

    // ---- subject access ------------------------------------------------

    /// Address of subject char at position `pos` (a char index).
    fn char_addr(&mut self, pos: Value) -> Value {
        if self.wide {
            let two = self.i32c(2);
            let byte_off = self.binop(Operator::I32Mul, pos, two, Type::I32);
            self.add(self.input_v(), byte_off)
        } else {
            self.add(self.input_v(), pos)
        }
    }

    fn input_v(&self) -> Value {
        self.input
    }

    /// Load one subject char at `pos`.
    fn load_char(&mut self, pos: Value) -> Value {
        let a = self.char_addr(pos);
        if self.wide {
            self.load16(a)
        } else {
            self.load8(a)
        }
    }

    /// Load 2 subject chars at `pos` packed little-endian (matches the
    /// interpreter's `c | next << (8*sizeof(Char))`).
    fn load_2_chars(&mut self, pos: Value) -> Value {
        let a = self.char_addr(pos);
        if self.wide {
            self.load32_raw(a)
        } else {
            self.load16(a)
        }
    }

    /// Load 4 subject chars (latin1 only) packed little-endian.
    fn load_4_chars(&mut self, pos: Value) -> Value {
        let a = self.char_addr(pos);
        self.load32_raw(a)
    }

    // ---- state helpers ---------------------------------------------------

    fn cur_pos(&self) -> Value {
        self.st[0]
    }
    fn cur_char(&self) -> Value {
        self.st[1]
    }
    fn sp(&self) -> Value {
        self.st[2]
    }
    fn btcnt(&self) -> Value {
        self.st[3]
    }
    fn reg(&self, i: u32) -> Value {
        self.st[4 + i as usize]
    }
    fn set_pos(&mut self, v: Value) {
        self.st[0] = v;
    }
    fn set_char(&mut self, v: Value) {
        self.st[1] = v;
    }
    fn set_sp(&mut self, v: Value) {
        self.st[2] = v;
    }
    fn set_btcnt(&mut self, v: Value) {
        self.st[3] = v;
    }
    fn set_reg(&mut self, i: u32, v: Value) {
        self.st[4 + i as usize] = v;
    }

    fn check_reg(&self, i: u32) -> Result<(), String> {
        if i >= self.nregs {
            Err(format!("register index {} out of range", i))
        } else {
            Ok(())
        }
    }

    // ---- control flow ----------------------------------------------------

    fn target(&mut self, off: u32) -> Result<BlockTarget, String> {
        if self.route_back && off <= self.off {
            let id = self.dispatch_id(off);
            let idv = self.i32c(id);
            return Ok(self.dispatch_target(idv));
        }
        let block = *self
            .blocks
            .get(&off)
            .ok_or_else(|| format!("jump to non-leader offset {}", off))?;
        Ok(BlockTarget {
            block,
            args: self.st.clone(),
        })
    }

    fn dispatch_id(&mut self, off: u32) -> u32 {
        *self.bt_ids.entry(off).or_insert_with(|| {
            self.bt_targets.push(off);
            self.bt_targets.len() as u32 - 1
        })
    }

    /// The dispatcher with the label id `id` and the current state.
    fn dispatch_target(&mut self, id: Value) -> BlockTarget {
        if self.dispatch.is_none() {
            let b = self.body.add_block();
            let idp = self.body.add_blockparam(b, Type::I32);
            let ps = (0..self.st.len())
                .map(|_| self.body.add_blockparam(b, Type::I32))
                .collect();
            self.dispatch = Some((b, idp, ps));
        }
        let mut args = vec![id];
        args.extend(self.st.iter().copied());
        BlockTarget {
            block: self.dispatch.as_ref().unwrap().0,
            args,
        }
    }

    /// `CondBr(cond) ? goto label(off) : fall through` (the universal
    /// check-op shape). Continues emission in a fresh anonymous block.
    fn cond_jump(&mut self, cond: Value, off: u32) -> Result<(), String> {
        let t = self.target(off)?;
        let f = self.body.add_block();
        self.body.set_terminator(
            self.cur,
            Terminator::CondBr {
                cond,
                if_true: t,
                if_false: BlockTarget {
                    block: f,
                    args: vec![],
                },
            },
        );
        self.cur = f;
        Ok(())
    }

    /// Same but the *false* edge jumps and the true edge falls through.
    fn cond_jump_inv(&mut self, cond: Value, off: u32) -> Result<(), String> {
        let t = self.target(off)?;
        let f = self.body.add_block();
        self.body.set_terminator(
            self.cur,
            Terminator::CondBr {
                cond,
                if_true: BlockTarget {
                    block: f,
                    args: vec![],
                },
                if_false: t,
            },
        );
        self.cur = f;
        Ok(())
    }

    /// Branch to `off` on the check `cond` for a paired positive/negative
    /// bytecode: the positive op jumps when `cond` holds, the negative op
    /// when it does not.
    fn cond_jump_polar(&mut self, positive: bool, cond: Value, off: u32) -> Result<(), String> {
        if positive {
            self.cond_jump(cond, off)
        } else {
            self.cond_jump_inv(cond, off)
        }
    }

    fn goto(&mut self, off: u32) -> Result<(), String> {
        let t = self.target(off)?;
        self.body
            .set_terminator(self.cur, Terminator::Br { target: t });
        Ok(())
    }

    fn ret(&mut self, code: u32) {
        let v = self.i32c(code);
        self.body
            .set_terminator(self.cur, Terminator::Return { values: vec![v] });
    }

    fn retry_target(&mut self) -> BlockTarget {
        let blk = match self.retry_blk {
            Some(b) => b,
            None => {
                let b = self.body.add_block();
                let saved = self.cur;
                self.cur = b;
                self.ret(REGEX_STATUS_RETRY);
                self.cur = saved;
                self.retry_blk = Some(b);
                b
            }
        };
        BlockTarget {
            block: blk,
            args: vec![],
        }
    }

    /// Branch to `retry` when `cond` holds; else continue.
    fn retry_if(&mut self, cond: Value) {
        let t = self.retry_target();
        let f = self.body.add_block();
        self.body.set_terminator(
            self.cur,
            Terminator::CondBr {
                cond,
                if_true: t,
                if_false: BlockTarget {
                    block: f,
                    args: vec![],
                },
            },
        );
        self.cur = f;
    }

    // ---- backtrack stack ---------------------------------------------------

    /// Push `v` (an arbitrary i32) onto the backtrack stack.
    fn bt_push(&mut self, v: Value) {
        let ovf = self.binop(Operator::I32GeU, self.sp(), self.bt_cap, Type::I32);
        self.retry_if(ovf);
        let four = self.i32c(4);
        let off = self.binop(Operator::I32Mul, self.sp(), four, Type::I32);
        let addr = self.add(self.bt_base, off);
        self.store_i32(addr, 0, v);
        let sp1 = self.addk(self.sp(), 1);
        self.set_sp(sp1);
    }

    /// Pop the top of the backtrack stack.
    fn bt_pop(&mut self) -> Value {
        let sp1 = self.addk(self.sp(), -1);
        self.set_sp(sp1);
        let four = self.i32c(4);
        let off = self.binop(Operator::I32Mul, sp1, four, Type::I32);
        let addr = self.add(self.bt_base, off);
        self.load_i32(addr, 0)
    }

    fn bt_peek(&mut self) -> Value {
        let sp1 = self.addk(self.sp(), -1);
        let four = self.i32c(4);
        let off = self.binop(Operator::I32Mul, sp1, four, Type::I32);
        let addr = self.add(self.bt_base, off);
        self.load_i32(addr, 0)
    }

    // ---- bit tables ----------------------------------------------------------

    /// Test bit `ch & 127` of the inline 16-byte table (branch-free).
    fn bit_in_table(&mut self, ch: Value, table: &[u8; 16]) -> Value {
        let lo = u64::from_le_bytes(table[0..8].try_into().unwrap());
        let hi = u64::from_le_bytes(table[8..16].try_into().unwrap());
        let c127 = self.i32c(127);
        let idx = self.binop(Operator::I32And, ch, c127, Type::I32);
        let c63 = self.i32c(63);
        let sh32 = self.binop(Operator::I32And, idx, c63, Type::I32);
        let sh = self.unop(Operator::I64ExtendI32U, sh32, Type::I64);
        let lo_v = self.i64c(lo);
        let hi_v = self.i64c(hi);
        let slo = self.binop(Operator::I64ShrU, lo_v, sh, Type::I64);
        let shi = self.binop(Operator::I64ShrU, hi_v, sh, Type::I64);
        // use_hi = (idx >> 6) & 1; mask = 0 - use_hi (all-ones if hi).
        let c6 = self.i32c(6);
        let use_hi32 = self.binop(Operator::I32ShrU, idx, c6, Type::I32);
        let use_hi = self.unop(Operator::I64ExtendI32U, use_hi32, Type::I64);
        let zero = self.i64c(0);
        let mask = self.binop(Operator::I64Sub, zero, use_hi, Type::I64);
        let ones = self.i64c(u64::MAX);
        let nmask = self.binop(Operator::I64Xor, mask, ones, Type::I64);
        let a = self.binop(Operator::I64And, shi, mask, Type::I64);
        let b = self.binop(Operator::I64And, slo, nmask, Type::I64);
        let word = self.binop(Operator::I64Or, a, b, Type::I64);
        let w32 = self.unop(Operator::I32WrapI64, word, Type::I32);
        let one = self.i32c(1);
        self.binop(Operator::I32And, w32, one, Type::I32)
    }

    // ---- character and bounds tests ------------------------------------------

    /// `lo <= ch <= hi`, unsigned.
    fn in_range(&mut self, ch: Value, lo: u32, hi: u32) -> Value {
        let lov = self.i32c(lo);
        let rel = self.binop(Operator::I32Sub, ch, lov, Type::I32);
        let span = self.i32c(hi - lo);
        self.binop(Operator::I32LeU, rel, span, Type::I32)
    }

    fn is_char(&mut self, ch: Value, c: u32) -> Value {
        let cv = self.i32c(c);
        self.binop(Operator::I32Eq, ch, cv, Type::I32)
    }

    fn or(&mut self, a: Value, b: Value) -> Value {
        self.binop(Operator::I32Or, a, b, Type::I32)
    }

    fn masked_eq(&mut self, ch: Value, m: Masked) -> Value {
        let mask = self.i32c(m.mask);
        let masked = self.binop(Operator::I32And, ch, mask, Type::I32);
        self.is_char(masked, m.value)
    }

    fn in_class(&mut self, ch: Value, class: CharClass) -> Value {
        match class {
            CharClass::Latin1Whitespace => {
                let space = self.is_char(ch, 0x20);
                let ctl = self.in_range(ch, 0x09, 0x0D);
                let nbsp = self.is_char(ch, 0xA0);
                let a = self.or(space, ctl);
                self.or(a, nbsp)
            }
            CharClass::Word => {
                let digit = self.in_range(ch, 0x30, 0x39);
                let bit = self.i32c(0x20);
                let lower = self.or(ch, bit);
                let letter = self.in_range(lower, 0x61, 0x7A);
                let underscore = self.is_char(ch, 0x5F);
                let a = self.or(digit, letter);
                self.or(a, underscore)
            }
            CharClass::Digit => self.in_range(ch, 0x30, 0x39),
            CharClass::LineTerminator => {
                let lf = self.is_char(ch, 0x0A);
                let cr = self.is_char(ch, 0x0D);
                // Never true for a Latin-1 character.
                let sep = self.in_range(ch, 0x2028, 0x2029);
                let a = self.or(lf, cr);
                self.or(a, sep)
            }
            CharClass::Not(c) => {
                let v = self.in_class(ch, *c);
                self.unop(Operator::I32Eqz, v, Type::I32)
            }
            CharClass::Everything => self.i32c(1),
        }
    }

    fn skip_test(&mut self, ch: Value, test: &SkipTest) -> Value {
        match *test {
            SkipTest::Char(c) => self.is_char(ch, c),
            SkipTest::CharAnd { value, mask } => self.masked_eq(ch, Masked { value, mask }),
            SkipTest::CharOrChar(c1, c2) => {
                let e1 = self.is_char(ch, c1);
                let e2 = self.is_char(ch, c2);
                self.or(e1, e2)
            }
            SkipTest::BitInTable(ref table) => self.bit_in_table(ch, table),
            SkipTest::GtOrNotBitInTable(limit, ref table) => {
                let lv = self.i32c(limit);
                let gt = self.binop(Operator::I32GtU, ch, lv, Type::I32);
                let bit = self.bit_in_table(ch, table);
                let not_bit = self.unop(Operator::I32Eqz, bit, Type::I32);
                self.or(gt, not_bit)
            }
        }
    }

    /// Whether `bound` holds for the current position.
    fn in_bounds(&mut self, bound: Bound) -> Value {
        // A negative position is a large unsigned one.
        let pos = self.addk(self.cur_pos(), bound.off);
        let op = if bound.end_ok {
            Operator::I32LeU
        } else {
            Operator::I32LtU
        };
        self.binop(op, pos, self.len, Type::I32)
    }
}

/// Translate one program. On success, returns the finished body for the
/// 6-i32-param -> i32 regex ABI signature.
pub fn translate(
    module: &Module,
    sig: Signature,
    mem: Memory,
    ci_helper: Option<Func>,
    inp: &RegexTranslateInput,
) -> Result<FunctionBody, String> {
    let bc = inp.bytecode;
    if bc.len() > MAX_BYTECODE_LEN || bc.len() < 4 || bc.len() % 4 != 0 {
        return Err(format!("bytecode length {} unsupported", bc.len()));
    }
    if inp.total_regs > MAX_REGISTERS {
        return Err(format!("register count {} too large", inp.total_regs));
    }
    if inp.output_regs > inp.total_regs {
        return Err("output regs exceed total".to_string());
    }

    let mut insns: Vec<Insn> = Vec::new();
    let mut off = 0usize;
    while off < bc.len() {
        if off + 4 > bc.len() {
            return Err("truncated instruction".to_string());
        }
        let (op, len) = format::decode(bc, off)?;
        insns.push(Insn { op, off });
        off += len;
    }
    translate_insns(module, sig, mem, ci_helper, inp, &insns)
}

/// Translate the decoded instructions `insns`. `inp.bytecode` is not used.
fn translate_insns(
    module: &Module,
    sig: Signature,
    mem: Memory,
    ci_helper: Option<Func>,
    inp: &RegexTranslateInput,
    insns: &[Insn],
) -> Result<FunctionBody, String> {
    // ---- pass 1: collect leaders + BT labels.
    let mut leaders: Vec<u32> = vec![0];
    let mut bt_ids: HashMap<u32, u32> = HashMap::new();
    let mut bt_targets: Vec<u32> = Vec::new();
    for insn in insns {
        leaders.extend(insn.op.targets());
        if let Op::PushBt(t) = insn.op {
            bt_ids.entry(t).or_insert_with(|| {
                bt_targets.push(t);
                bt_targets.len() as u32 - 1
            });
        }
    }
    if bt_targets.len() > MAX_BT_LABELS {
        return Err("too many backtrack labels".to_string());
    }
    leaders.sort_unstable();
    leaders.dedup();
    // Leaders must fall on instruction boundaries.
    {
        let starts: std::collections::HashSet<u32> = insns.iter().map(|i| i.off as u32).collect();
        for &l in &leaders {
            if !starts.contains(&l) {
                return Err(format!("leader {} not at instruction boundary", l));
            }
        }
    }

    // ---- set up function body & blocks.
    let mut body = FunctionBody::new(module, sig);
    let entry = body.entry;
    let input = body.blocks[entry].params[0].1;
    let len = body.blocks[entry].params[1].1;
    let start = body.blocks[entry].params[2].1;
    let out_ptr = body.blocks[entry].params[3].1;
    let bt_base = body.blocks[entry].params[4].1;
    let bt_cap = body.blocks[entry].params[5].1;

    let nstate = 4 + inp.total_regs as usize;
    let mut blocks: HashMap<u32, Block> = HashMap::new();
    for &l in &leaders {
        let b = body.add_block();
        for _ in 0..nstate {
            body.add_blockparam(b, Type::I32);
        }
        blocks.insert(l, b);
    }

    let mut cx = Ctx {
        body,
        cur: entry,
        mem,
        wide: inp.wide,
        nregs: inp.total_regs,
        output_regs: inp.output_regs,
        ci_helper,
        input,
        len,
        start,
        out_ptr,
        bt_base,
        bt_cap,
        st: vec![],
        blocks,
        bt_ids,
        bt_targets,
        route_back: format::ROUTE_BACK,
        off: 0,
        dispatch: None,
        retry_blk: None,
    };

    // ---- entry: initial state, current_char = subject[start-1] or '\n'.
    {
        let zero = cx.i32c(0);
        let minus1 = cx.i32c(u32::MAX);
        let mut init: Vec<Value> = Vec::with_capacity(nstate);
        init.push(cx.start); // current
        init.push(zero); // current_char placeholder, patched per-arm below
        init.push(zero); // sp
        init.push(zero); // bt count
        for i in 0..inp.total_regs {
            let unset = format::INIT_ALL_REGISTERS || i < inp.output_regs;
            init.push(if unset { minus1 } else { zero });
        }
        // The entry is a jump to offset 0, which `target` treats as backward.
        let have_prev = cx.binop(Operator::I32GtS, cx.start, zero, Type::I32);
        let ld_blk = cx.body.add_block();
        let nl_blk = cx.body.add_block();
        cx.body.set_terminator(
            cx.cur,
            Terminator::CondBr {
                cond: have_prev,
                if_true: BlockTarget {
                    block: ld_blk,
                    args: vec![],
                },
                if_false: BlockTarget {
                    block: nl_blk,
                    args: vec![],
                },
            },
        );
        cx.cur = ld_blk;
        let prev_pos = cx.addk(cx.start, -1);
        let prev = cx.load_char(prev_pos);
        cx.st = init.clone();
        cx.set_char(prev);
        cx.goto(0)?;
        cx.cur = nl_blk;
        let nl = cx.i32c('\n' as u32);
        cx.st = init;
        cx.set_char(nl);
        cx.goto(0)?;
    }

    // ---- pass 2: translate instructions linearly.
    let mut dead = true; // until we enter block 0
    for Insn { op, off } in insns {
        let off32 = *off as u32;
        let prev_off = std::mem::replace(&mut cx.off, off32);
        if let Some(&blk) = cx.blocks.get(&off32) {
            if !dead {
                // Fall through into the leader.
                cx.off = prev_off;
                let t = cx.target(off32)?;
                cx.off = off32;
                cx.body.set_terminator(cx.cur, Terminator::Br { target: t });
            }
            cx.cur = blk;
            cx.st = cx.body.blocks[blk].params.iter().map(|&(_, v)| v).collect();
            dead = false;
        } else if dead {
            continue;
        }

        match *op {
            Op::Break => cx.ret(REGEX_STATUS_RETRY),
            Op::PushCp => {
                let v = cx.cur_pos();
                cx.bt_push(v);
            }
            Op::PushBt(to) => {
                let id = cx.bt_ids[&to];
                let idv = cx.i32c(id);
                cx.bt_push(idv);
            }
            Op::PushReg(r) => {
                cx.check_reg(r)?;
                let v = cx.reg(r);
                cx.bt_push(v);
            }
            Op::SetReg(r, value) => {
                cx.check_reg(r)?;
                let v = cx.i32c(value as u32);
                cx.set_reg(r, v);
            }
            Op::ClearRegs(from, to) => {
                if from > to {
                    return Err(format!("empty register range {from}..={to}"));
                }
                cx.check_reg(to)?;
                let v = cx.i32c(u32::MAX);
                for r in from..=to {
                    cx.set_reg(r, v);
                }
            }
            Op::AdvanceReg(r, by) => {
                cx.check_reg(r)?;
                let v = cx.addk(cx.reg(r), by);
                cx.set_reg(r, v);
            }
            Op::SetRegToCp(r, by) => {
                cx.check_reg(r)?;
                let v = cx.addk(cx.cur_pos(), by);
                cx.set_reg(r, v);
            }
            Op::SetCpToReg(r) => {
                cx.check_reg(r)?;
                let v = cx.reg(r);
                cx.set_pos(v);
            }
            Op::SetRegToSp(r) => {
                cx.check_reg(r)?;
                let v = cx.sp();
                cx.set_reg(r, v);
            }
            Op::SetSpToReg(r) => {
                cx.check_reg(r)?;
                let v = cx.reg(r);
                cx.set_sp(v);
            }
            Op::PopCp => {
                let v = cx.bt_pop();
                cx.set_pos(v);
            }
            Op::PopReg(r) => {
                cx.check_reg(r)?;
                let v = cx.bt_pop();
                cx.set_reg(r, v);
            }
            Op::PopBt => {
                // Backtrack budget: give up to the interpreter past it.
                let cnt = cx.addk(cx.btcnt(), 1);
                cx.set_btcnt(cnt);
                let budget = cx.i32c(BT_BUDGET);
                let over = cx.binop(Operator::I32GeU, cnt, budget, Type::I32);
                cx.retry_if(over);
                let id = cx.bt_pop();
                let target = cx.dispatch_target(id);
                cx.body.set_terminator(cx.cur, Terminator::Br { target });
            }
            Op::Fail => cx.ret(REGEX_STATUS_FAILURE),
            Op::Succeed => {
                for k in 0..cx.output_regs {
                    let v = cx.reg(k);
                    cx.store_i32(cx.out_ptr, 4 * k, v);
                }
                cx.ret(REGEX_STATUS_SUCCESS);
            }
            Op::AdvanceCp(by) => {
                let v = cx.addk(cx.cur_pos(), by);
                cx.set_pos(v);
            }
            Op::Goto(to) => cx.goto(to)?,
            Op::AdvanceCpAndGoto(by, to) => {
                let v = cx.addk(cx.cur_pos(), by);
                cx.set_pos(v);
                cx.goto(to)?;
            }
            Op::CheckFixedLength(to) => {
                // If current == tos: pop and jump; else fall through.
                let tos = cx.bt_peek();
                let eq = cx.binop(Operator::I32Eq, cx.cur_pos(), tos, Type::I32);
                let sp1 = cx.addk(cx.sp(), -1);
                let saved_sp = cx.sp();
                cx.set_sp(sp1);
                cx.cond_jump(eq, to)?;
                cx.set_sp(saved_sp);
            }
            Op::Load { chars, off, oob } => {
                if inp.wide && chars == 4 {
                    return Err("4-character load in wide program".to_string());
                }
                let pos = cx.addk(cx.cur_pos(), off);
                if let Some(to) = oob {
                    let out = if chars == 1 {
                        cx.binop(Operator::I32GeU, pos, cx.len, Type::I32)
                    } else {
                        // pos + n > len || pos < 0, computed in 32-bit
                        // signed-safe space (guards len < n too).
                        cx.oob_span(pos, chars as i32)
                    };
                    cx.cond_jump(out, to)?;
                }
                let c = match chars {
                    1 => cx.load_char(pos),
                    2 => cx.load_2_chars(pos),
                    _ => cx.load_4_chars(pos),
                };
                cx.set_char(c);
            }
            Op::Check {
                value,
                minus,
                mask,
                jump_if_eq,
                to,
            } => {
                let mut c = cx.cur_char();
                if minus != 0 {
                    let mv = cx.i32c(minus);
                    c = cx.binop(Operator::I32Sub, c, mv, Type::I32);
                }
                let eq = match mask {
                    Some(mask) => cx.masked_eq(c, Masked { value, mask }),
                    None => cx.is_char(c, value),
                };
                cx.cond_jump_polar(jump_if_eq, eq, to)?;
            }
            Op::CheckRange {
                from,
                until,
                jump_if_in,
                to,
            } => {
                let fromv = cx.i32c(from);
                let untilv = cx.i32c(until);
                let ge = cx.binop(Operator::I32GeU, cx.cur_char(), fromv, Type::I32);
                let le = cx.binop(Operator::I32LeU, cx.cur_char(), untilv, Type::I32);
                let inr = cx.binop(Operator::I32And, ge, le, Type::I32);
                cx.cond_jump_polar(jump_if_in, inr, to)?;
            }
            Op::CheckBitInTable(ref table, to) => {
                let bit = cx.bit_in_table(cx.cur_char(), table);
                cx.cond_jump(bit, to)?;
            }
            Op::CheckLt(limit, to) => {
                let limit = cx.i32c(limit);
                let lt = cx.binop(Operator::I32LtU, cx.cur_char(), limit, Type::I32);
                cx.cond_jump(lt, to)?;
            }
            Op::CheckGt(limit, to) => {
                let limit = cx.i32c(limit);
                let gt = cx.binop(Operator::I32GtU, cx.cur_char(), limit, Type::I32);
                cx.cond_jump(gt, to)?;
            }
            Op::CheckClass(class, to) => {
                if inp.wide && class == CharClass::Latin1Whitespace {
                    return Err("Latin-1 whitespace check in wide program".to_string());
                }
                let hit = cx.in_class(cx.cur_char(), class);
                cx.cond_jump_inv(hit, to)?;
            }
            Op::RegLt(r, comparand, to) => {
                cx.check_reg(r)?;
                let c = cx.i32c(comparand as u32);
                let lt = cx.binop(Operator::I32LtS, cx.reg(r), c, Type::I32);
                cx.cond_jump(lt, to)?;
            }
            Op::RegGe(r, comparand, to) => {
                cx.check_reg(r)?;
                let c = cx.i32c(comparand as u32);
                let ge = cx.binop(Operator::I32GeS, cx.reg(r), c, Type::I32);
                cx.cond_jump(ge, to)?;
            }
            Op::RegEqPos(r, to) => {
                cx.check_reg(r)?;
                let eq = cx.binop(Operator::I32Eq, cx.reg(r), cx.cur_pos(), Type::I32);
                cx.cond_jump(eq, to)?;
            }
            Op::RegsNotEqual(r1, r2, to) => {
                cx.check_reg(r1)?;
                cx.check_reg(r2)?;
                let eq = cx.binop(Operator::I32Eq, cx.reg(r1), cx.reg(r2), Type::I32);
                cx.cond_jump_inv(eq, to)?;
            }
            Op::CheckAtStart(by, to) | Op::CheckNotAtStart(by, to) => {
                let pos = cx.addk(cx.cur_pos(), by);
                let at = cx.is_char(pos, 0);
                cx.cond_jump_polar(matches!(op, Op::CheckAtStart(..)), at, to)?;
            }
            Op::SetCpFromEnd(by) => {
                // if (len - current > by) { current = len - by;
                //                           current_char = subject[current-1]; }
                let diff = cx.binop(Operator::I32Sub, cx.len, cx.cur_pos(), Type::I32);
                let byv = cx.i32c(by as u32);
                let cond = cx.binop(Operator::I32GtS, diff, byv, Type::I32);
                let upd = cx.body.add_block();
                let join = cx.body.add_block();
                let jp_pos = cx.body.add_blockparam(join, Type::I32);
                let jp_char = cx.body.add_blockparam(join, Type::I32);
                cx.body.set_terminator(
                    cx.cur,
                    Terminator::CondBr {
                        cond,
                        if_true: BlockTarget {
                            block: upd,
                            args: vec![],
                        },
                        if_false: BlockTarget {
                            block: join,
                            args: vec![cx.cur_pos(), cx.cur_char()],
                        },
                    },
                );
                cx.cur = upd;
                let new_pos = cx.binop(Operator::I32Sub, cx.len, byv, Type::I32);
                let prev_pos = cx.addk(new_pos, -1);
                let new_char = cx.load_char(prev_pos);
                cx.body.set_terminator(
                    upd,
                    Terminator::Br {
                        target: BlockTarget {
                            block: join,
                            args: vec![new_pos, new_char],
                        },
                    },
                );
                cx.cur = join;
                cx.set_pos(jp_pos);
                cx.set_char(jp_char);
            }
            Op::CheckPosition(bound, to) => {
                let ok = cx.in_bounds(bound);
                cx.cond_jump_inv(ok, to)?;
            }
            Op::BackRef {
                reg,
                no_case,
                unicode,
                backward,
                to,
            } => emit_backref(&mut cx, reg, no_case, unicode, backward, to)?,
            Op::Skip {
                off,
                advance,
                bound,
                ref test,
                on_match,
                on_no_match,
            } => {
                let hdr = cx.loop_header();
                let ok = cx.in_bounds(bound);
                cx.cond_jump_inv(ok, on_no_match)?;
                let pos = cx.addk(cx.cur_pos(), off);
                let ch = cx.load_char(pos);
                cx.set_char(ch);
                let hit = cx.skip_test(ch, test);
                cx.cond_jump(hit, on_match)?;
                cx.advance_to(hdr, advance);
            }
            Op::SkipMasked(ref skip) => emit_skip_masked(&mut cx, skip)?,
            Op::SkipMasked3(ref skip) => emit_skip_masked3(&mut cx, skip)?,
        }
        if op.is_unconditional() {
            dead = true;
        }
    }

    // A body that runs off the end would be malformed bytecode.
    if !dead {
        cx.ret(REGEX_STATUS_RETRY);
    }

    // ---- finalize the backtrack dispatcher.
    if let Some((dblk, idp, ps)) = cx.dispatch.take() {
        let default = cx.retry_target();
        let mut targets: Vec<BlockTarget> = Vec::with_capacity(cx.bt_targets.len());
        for k in 0..cx.bt_targets.len() {
            let offt = cx.bt_targets[k];
            let block = cx.blocks[&offt];
            targets.push(BlockTarget {
                block,
                args: ps.clone(),
            });
        }
        if targets.is_empty() {
            cx.body
                .set_terminator(dblk, Terminator::Br { target: default });
        } else {
            cx.body.set_terminator(
                dblk,
                Terminator::Select {
                    value: idp,
                    targets,
                    default,
                },
            );
        }
    }

    Ok(cx.body)
}

impl Ctx {
    /// Continue in a new loop header, whose parameters are the position and the
    /// current character. Everything else is invariant in the skip loops.
    fn loop_header(&mut self) -> Block {
        let hdr = self.body.add_block();
        let pos = self.body.add_blockparam(hdr, Type::I32);
        let ch = self.body.add_blockparam(hdr, Type::I32);
        self.advance_to(hdr, 0);
        self.cur = hdr;
        self.set_pos(pos);
        self.set_char(ch);
        hdr
    }

    /// Advance the position by `by` and jump to the loop header `hdr`. Emission
    /// must continue in another block.
    fn advance_to(&mut self, hdr: Block, by: i32) {
        let next = self.addk(self.cur_pos(), by);
        let args = vec![next, self.cur_char()];
        self.body.set_terminator(
            self.cur,
            Terminator::Br {
                target: BlockTarget { block: hdr, args },
            },
        );
    }

    /// Branch on `cond` and continue where it is true. Returns the block for
    /// false, which the caller must emit.
    fn branch(&mut self, cond: Value) -> Block {
        let (yes, no) = (self.body.add_block(), self.body.add_block());
        self.body.set_terminator(
            self.cur,
            Terminator::CondBr {
                cond,
                if_true: BlockTarget {
                    block: yes,
                    args: vec![],
                },
                if_false: BlockTarget {
                    block: no,
                    args: vec![],
                },
            },
        );
        self.cur = yes;
        no
    }

    fn load_masked_chars(&mut self, off: i32) -> Result<Value, String> {
        if self.wide {
            return Err("4-character skip loop in wide program".to_string());
        }
        let pos = self.addk(self.cur_pos(), off);
        let ch = self.load_4_chars(pos);
        self.set_char(ch);
        Ok(ch)
    }
}

fn emit_skip_masked(cx: &mut Ctx, skip: &SkipMasked) -> Result<(), String> {
    let hdr = cx.loop_header();
    let ok = cx.in_bounds(Bound {
        off: skip.max_off,
        end_ok: false,
    });
    cx.cond_jump_inv(ok, skip.on_failure)?;
    let ch = cx.load_masked_chars(skip.off)?;
    let both = cx.masked_eq(ch, skip.both);
    let next = cx.branch(both);
    for (test, to) in [skip.first, skip.second] {
        let hit = cx.masked_eq(ch, test);
        cx.cond_jump(hit, to)?;
    }
    cx.advance_to(hdr, skip.advance);
    cx.cur = next;
    cx.advance_to(hdr, skip.advance);
    Ok(())
}

fn emit_skip_masked3(cx: &mut Ctx, skip: &SkipMasked3) -> Result<(), String> {
    let outer = cx.loop_header();

    // Skip to a character in the table, or to the end.
    let inner = cx.loop_header();
    let found = cx.body.add_block();
    let pos = cx.body.add_blockparam(found, Type::I32);
    let ch = cx.body.add_blockparam(found, Type::I32);
    let ok = cx.in_bounds(Bound {
        off: skip.table_off,
        end_ok: false,
    });
    let end = cx.branch(ok);
    let load_pos = cx.addk(cx.cur_pos(), skip.table_off);
    let loaded = cx.load_char(load_pos);
    let at_end = cx.st.clone();
    cx.set_char(loaded);
    let hit = cx.bit_in_table(loaded, &skip.table);
    let miss = cx.branch(hit);
    cx.advance_to(found, 0);
    cx.cur = miss;
    cx.advance_to(inner, skip.table_advance);
    cx.cur = end;
    cx.st = at_end;
    cx.advance_to(found, 0);
    cx.cur = found;
    cx.set_pos(pos);
    cx.set_char(ch);

    let ok = cx.in_bounds(Bound {
        off: skip.check_off,
        end_ok: false,
    });
    cx.cond_jump_inv(ok, skip.on_failure)?;
    let ch = cx.load_masked_chars(skip.pre_off)?;
    let state = cx.st.clone();
    let hit = cx.masked_eq(ch, skip.pre);
    let no_pre = cx.branch(hit);

    let pos = cx.addk(cx.cur_pos(), skip.off);
    let oob = cx.oob_span(pos, 4);
    let in_subject = cx.unop(Operator::I32Eqz, oob, Type::I32);
    let too_short = cx.branch(in_subject);
    let ch = cx.load_masked_chars(skip.off)?;
    for (test, to) in skip.tests {
        let hit = cx.masked_eq(ch, test);
        cx.cond_jump(hit, to)?;
    }
    cx.advance_to(outer, skip.advance);

    for block in [no_pre, too_short] {
        cx.cur = block;
        cx.st = state.clone();
        cx.advance_to(outer, skip.advance);
    }
    Ok(())
}

/// Check a back reference to the capture in registers `r` and `r + 1`.
/// `target_off` is the on-mismatch label.
fn emit_backref(
    cx: &mut Ctx,
    r: u32,
    no_case: bool,
    unicode: bool,
    backward: bool,
    target_off: u32,
) -> Result<(), String> {
    cx.check_reg(r)?;
    cx.check_reg(r + 1)?;
    let from = cx.reg(r);
    let to = cx.reg(r + 1);
    let len_ = cx.binop(Operator::I32Sub, to, from, Type::I32);

    // Join block carries the (possibly advanced) current position.
    let join = cx.body.add_block();
    let jp_pos = cx.body.add_blockparam(join, Type::I32);

    let z = cx.i32c(0);
    let from_ok = cx.binop(Operator::I32GeS, from, z, Type::I32);
    let len_ok = cx.binop(Operator::I32GtS, len_, z, Type::I32);
    let active = cx.binop(Operator::I32And, from_ok, len_ok, Type::I32);
    let chk = cx.body.add_block();
    cx.body.set_terminator(
        cx.cur,
        Terminator::CondBr {
            cond: active,
            if_true: BlockTarget {
                block: chk,
                args: vec![],
            },
            if_false: BlockTarget {
                block: join,
                args: vec![cx.cur_pos()],
            },
        },
    );
    cx.cur = chk;

    // Bounds check + comparison base.
    let cmp_base;
    let new_pos;
    if backward {
        // current - len < 0 -> mismatch target.
        let base = cx.binop(Operator::I32Sub, cx.cur_pos(), len_, Type::I32);
        let oob = cx.binop(Operator::I32LtS, base, z, Type::I32);
        cx.cond_jump(oob, target_off)?;
        cmp_base = base;
        new_pos = base;
    } else {
        // current + len > subject.length -> mismatch target.
        let end = cx.add(cx.cur_pos(), len_);
        let oob = cx.binop(Operator::I32GtS, end, cx.len, Type::I32);
        cx.cond_jump(oob, target_off)?;
        cmp_base = cx.cur_pos();
        new_pos = end;
    }

    if no_case && cx.wide {
        // Two-byte case-insensitive compare: engine helper (icu tables).
        let helper = cx
            .ci_helper
            .ok_or_else(|| "no case-insensitive helper available".to_string())?;
        let a = cx.char_addr(from);
        let b = cx.char_addr(cmp_base);
        let two = cx.i32c(2);
        let bytes = cx.binop(Operator::I32Mul, len_, two, Type::I32);
        let uni = cx.i32c(unicode as u32);
        let res = cx.call_i32(helper, &[a, b, bytes, uni]);
        let one = cx.i32c(1);
        let ne = cx.binop(Operator::I32Ne, res, one, Type::I32);
        cx.cond_jump(ne, target_off)?;
    } else {
        // Inline compare loop over i in [0, len_).
        let hdr = cx.body.add_block();
        let iv = cx.body.add_blockparam(hdr, Type::I32);
        cx.body.set_terminator(
            cx.cur,
            Terminator::Br {
                target: BlockTarget {
                    block: hdr,
                    args: vec![z],
                },
            },
        );
        cx.cur = hdr;
        let done = cx.binop(Operator::I32GeS, iv, len_, Type::I32);
        let body_blk = cx.body.add_block();
        let done_blk = cx.body.add_block();
        cx.body.set_terminator(
            hdr,
            Terminator::CondBr {
                cond: done,
                if_true: BlockTarget {
                    block: done_blk,
                    args: vec![],
                },
                if_false: BlockTarget {
                    block: body_blk,
                    args: vec![],
                },
            },
        );
        cx.cur = body_blk;
        let pa = cx.add(from, iv);
        let pb = cx.add(cmp_base, iv);
        let a = cx.load_char(pa);
        let b = cx.load_char(pb);
        let i1 = cx.addk(iv, 1);
        let cont = BlockTarget {
            block: hdr,
            args: vec![i1],
        };
        if !no_case {
            let ne = cx.binop(Operator::I32Ne, a, b, Type::I32);
            cx.cond_jump(ne, target_off)?;
            cx.body
                .set_terminator(cx.cur, Terminator::Br { target: cont });
        } else {
            // Latin1 no-case fold (also used for latin1 'unicode' variants:
            // for Latin1 characters the unicode flag makes no difference).
            let eq = cx.binop(Operator::I32Eq, a, b, Type::I32);
            let fold_blk = cx.body.add_block();
            cx.body.set_terminator(
                cx.cur,
                Terminator::CondBr {
                    cond: eq,
                    if_true: cont.clone(),
                    if_false: BlockTarget {
                        block: fold_blk,
                        args: vec![],
                    },
                },
            );
            cx.cur = fold_blk;
            let x20 = cx.i32c(0x20);
            let af = cx.binop(Operator::I32Or, a, x20, Type::I32);
            let bf = cx.binop(Operator::I32Or, b, x20, Type::I32);
            let ne = cx.binop(Operator::I32Ne, af, bf, Type::I32);
            cx.cond_jump(ne, target_off)?;
            // Letter test: (af - 'a') <= 25 || ((af - 224) <= 30 && af != 247).
            let ca = cx.i32c('a' as u32);
            let d1 = cx.binop(Operator::I32Sub, af, ca, Type::I32);
            let k25 = cx.i32c(25);
            let is_ascii = cx.binop(Operator::I32LeU, d1, k25, Type::I32);
            let c224 = cx.i32c(224);
            let d2 = cx.binop(Operator::I32Sub, af, c224, Type::I32);
            let k30 = cx.i32c(30);
            let in_hi = cx.binop(Operator::I32LeU, d2, k30, Type::I32);
            let c247 = cx.i32c(247);
            let not247 = cx.binop(Operator::I32Ne, af, c247, Type::I32);
            let hi_ok = cx.binop(Operator::I32And, in_hi, not247, Type::I32);
            let is_letter = cx.binop(Operator::I32Or, is_ascii, hi_ok, Type::I32);
            cx.cond_jump_inv(is_letter, target_off)?;
            cx.body
                .set_terminator(cx.cur, Terminator::Br { target: cont });
        }
        cx.cur = done_blk;
    }

    // Matched: advance current and rejoin the fall-through.
    cx.body.set_terminator(
        cx.cur,
        Terminator::Br {
            target: BlockTarget {
                block: join,
                args: vec![new_pos],
            },
        },
    );
    cx.cur = join;
    cx.set_pos(jp_pos);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use waffle::{ConstVal, FuncDecl, InterpContext, InterpResult, MemoryData, SignatureData};

    const INPUT: usize = 1024;
    const OUTPUT: usize = 256;
    const STACK: usize = 512;
    const STACK_LEN: u32 = 32;

    /// The status and output registers of a match with `ops`, whose offsets are
    /// their indices.
    fn run(ops: Vec<Op>, regs: u32, wide: bool, subject: &[u16], start: u32) -> (u32, Vec<i32>) {
        let mut m = Module::empty();
        let mem = m.memories.push(MemoryData {
            initial_pages: 1,
            maximum_pages: Some(1),
            segments: vec![],
        });
        let sig = m.signatures.push(SignatureData {
            params: vec![Type::I32; 6],
            returns: vec![Type::I32],
        });
        let insns: Vec<Insn> = ops
            .into_iter()
            .enumerate()
            .map(|(off, op)| Insn { op, off })
            .collect();
        let inp = RegexTranslateInput {
            bytecode: &[],
            wide,
            total_regs: regs,
            output_regs: regs,
        };
        let body = translate_insns(&m, sig, mem, None, &inp, &insns).unwrap();
        body.validate().unwrap();
        assert!(!format::ROUTE_BACK || body.verify_reducible().is_ok());
        let f = m.funcs.push(FuncDecl::Body(sig, "matcher".into(), body));
        let mut cx = InterpContext::new(&m).unwrap();
        cx.fuel = 1 << 20;
        let bytes: Vec<u8> = subject
            .iter()
            .flat_map(|&c| {
                let b = c.to_le_bytes();
                b[..if wide { 2 } else { 1 }].to_vec()
            })
            .collect();
        cx.memories[mem].data[INPUT..INPUT + bytes.len()].copy_from_slice(&bytes);
        let args = [
            INPUT as u32,
            subject.len() as u32,
            start,
            OUTPUT as u32,
            STACK as u32,
            STACK_LEN,
        ]
        .map(ConstVal::I32);
        let InterpResult::Ok(vals) = cx.call(&m, f, &args) else {
            panic!("trap or out of fuel");
        };
        let ConstVal::I32(status) = vals[0] else {
            panic!("not an i32");
        };
        let out = (0..regs as usize)
            .map(|r| insn::rd32(&cx.memories[mem].data, OUTPUT + 4 * r) as i32)
            .collect();
        (status, out)
    }

    /// Where `arm(k)` is the target number `k` of an instruction.
    fn arm(k: u32) -> u32 {
        2 + 3 * k
    }

    /// Run `op`, whose targets are `arm(1)..=arm(n)`. Returns the number of the
    /// target it jumped to, or 0 if it fell through, and the new position.
    fn taken(op: Op, n: u32, wide: bool, subject: &[u16], start: u32) -> (i32, i32) {
        let mut ops = vec![op, Op::Goto(arm(0))];
        for k in 0..=n {
            ops.extend([Op::SetReg(0, k as i32), Op::SetRegToCp(1, 0), Op::Succeed]);
        }
        let (status, out) = run(ops, 2, wide, subject, start);
        assert_eq!(status, REGEX_STATUS_SUCCESS);
        (out[0], out[1])
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, n: u32) -> u32 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (self.0 >> 33) as u32 % n
        }

        /// A string over a small alphabet, so that the tests below often match.
        fn subject(&mut self, max: u32) -> Vec<u16> {
            let len = self.below(max + 1);
            (0..len)
                .map(|_| u16::from(b'a') + self.below(3) as u16)
                .collect()
        }

        fn masked(&mut self) -> Masked {
            let mut m = Masked { value: 0, mask: 0 };
            for k in 0..4 {
                if self.below(2) == 0 {
                    m.mask |= 0xff << (8 * k);
                    m.value |= (u32::from(b'a') + self.below(3)) << (8 * k);
                }
            }
            m
        }
    }

    fn load4(s: &[u16], at: i32) -> u32 {
        (0..4)
            .map(|k| u32::from(s[at as usize + k]) << (8 * k))
            .sum()
    }

    fn matches(c: u32, m: Masked) -> bool {
        c & m.mask == m.value
    }

    fn table(chars: &[u8]) -> [u8; 16] {
        let mut t = [0; 16];
        for c in chars {
            t[usize::from(c & 127) >> 3] |= 1 << (c & 7);
        }
        t
    }

    /// `SkipUntilOneOfMasked` in the engine's interpreter.
    fn skip_masked(s: &SkipMasked, subject: &[u16], mut pos: i32) -> (i32, i32) {
        while pos + s.max_off < subject.len() as i32 {
            let c = load4(subject, pos + s.off);
            if matches(c, s.both) {
                if matches(c, s.first.0) {
                    return (1, pos);
                }
                if matches(c, s.second.0) {
                    return (2, pos);
                }
            }
            pos += s.advance;
        }
        (3, pos)
    }

    /// `SkipUntilOneOfMasked3` in the engine's interpreter.
    fn skip_masked3(s: &SkipMasked3, subject: &[u16], mut pos: i32) -> (i32, i32) {
        let len = subject.len() as i32;
        loop {
            while pos + s.table_off < len {
                let c = subject[(pos + s.table_off) as usize] & 127;
                if s.table[usize::from(c >> 3)] & (1 << (c & 7)) != 0 {
                    break;
                }
                pos += s.table_advance;
            }
            if pos + s.check_off >= len {
                return (4, pos);
            }
            if matches(load4(subject, pos + s.pre_off), s.pre) && pos + s.off + 4 <= len {
                let c = load4(subject, pos + s.off);
                for (k, &(test, _)) in s.tests.iter().enumerate() {
                    if matches(c, test) {
                        return (k as i32 + 1, pos);
                    }
                }
            }
            pos += s.advance;
        }
    }

    #[test]
    fn skip_masked_matches_the_interpreter() {
        let mut rng = Rng(1);
        let mut seen = [0; 4];
        for _ in 0..3000 {
            let off = rng.below(3) as i32;
            let skip = SkipMasked {
                off,
                advance: 1 + rng.below(3) as i32,
                max_off: off + 3 + rng.below(2) as i32,
                both: rng.masked(),
                first: (rng.masked(), arm(1)),
                second: (rng.masked(), arm(2)),
                on_failure: arm(3),
            };
            let subject = rng.subject(20);
            let start = rng.below(subject.len() as u32 + 1);
            let want = skip_masked(&skip, &subject, start as i32);
            seen[want.0 as usize] += 1;
            let op = Op::SkipMasked(Box::new(skip.clone()));
            let got = taken(op, 3, false, &subject, start);
            assert_eq!(got, want, "{skip:?} on {subject:?} from {start}");
        }
        assert!(seen[1..].iter().all(|&n| n > 50), "{seen:?}");
    }

    #[test]
    fn skip_masked3_matches_the_interpreter() {
        let mut rng = Rng(2);
        let mut seen = [0; 5];
        for _ in 0..5000 {
            let pre_off = rng.below(3) as i32;
            let skip = SkipMasked3 {
                table: table(&b"abc"[rng.below(3) as usize..]),
                table_off: rng.below(3) as i32,
                table_advance: 1 + rng.below(3) as i32,
                check_off: pre_off + 3 + rng.below(2) as i32,
                on_failure: arm(4),
                pre_off,
                pre: rng.masked(),
                off: rng.below(8) as i32,
                tests: [1, 2, 3].map(|k| (rng.masked(), arm(k))),
                advance: 1 + rng.below(3) as i32,
            };
            let subject = rng.subject(24);
            let start = rng.below(subject.len() as u32 + 1);
            let want = skip_masked3(&skip, &subject, start as i32);
            seen[want.0 as usize] += 1;
            let op = Op::SkipMasked3(Box::new(skip.clone()));
            let got = taken(op, 4, false, &subject, start);
            assert_eq!(got, want, "{skip:?} on {subject:?} from {start}");
        }
        assert!(seen[1..].iter().all(|&n| n > 50), "{seen:?}");
    }

    #[test]
    fn character_classes() {
        let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let is_newline = |c: char| matches!(c, '\n' | '\r' | '\u{2028}' | '\u{2029}');
        let is_latin1_space = |c: char| matches!(c, '\t'..='\r' | ' ' | '\u{A0}');
        let classes: [(CharClass, &dyn Fn(char) -> bool); 7] = [
            (CharClass::Word, &is_word),
            (CharClass::Not(&CharClass::Word), &|c| !is_word(c)),
            (CharClass::Digit, &|c| c.is_ascii_digit()),
            (CharClass::Not(&CharClass::Digit), &|c| !c.is_ascii_digit()),
            (CharClass::LineTerminator, &is_newline),
            (CharClass::Not(&CharClass::LineTerminator), &|c| {
                !is_newline(c)
            }),
            (CharClass::Everything, &|_| true),
        ];
        // The initial current character is the one before the start.
        let in_class = |class, wide, c: u16| {
            let op = Op::CheckClass(class, arm(1));
            taken(op, 1, wide, &[c], 1).0 == 0
        };
        let wide_chars = [
            0x100, 0x130, 0x141, 0x17F, 0x212A, 0x2027, 0x2028, 0x2029, 0x202A, 0xFFFF,
        ];
        for c in (0..256).chain(wide_chars) {
            let ch = char::from_u32(u32::from(c)).unwrap();
            for (class, want) in classes {
                assert_eq!(in_class(class, true, c), want(ch), "{class:?} {c:#x}");
                if c < 256 {
                    assert_eq!(in_class(class, false, c), want(ch), "{class:?} {c:#x}");
                }
            }
            if c < 256 {
                let space = in_class(CharClass::Latin1Whitespace, false, c);
                assert_eq!(space, is_latin1_space(ch), "{c:#x}");
            }
        }
    }

    /// `/^(?:a|b)*?c/`-like: a loop that is entered both directly and by
    /// backtracking into its middle.
    #[test]
    fn backtracks_into_a_loop() {
        let check = |c: char, to| Op::Check {
            value: u32::from(c),
            minus: 0,
            mask: None,
            jump_if_eq: false,
            to,
        };
        let load = |oob| Op::Load {
            chars: 1,
            off: 0,
            oob: Some(oob),
        };
        let ops = vec![
            Op::PushBt(10), // 0
            Op::SetRegToCp(0, 0),
            Op::PushCp, // 2: the loop
            Op::PushBt(7),
            load(9),
            check('c', 9),
            Op::Goto(12),
            Op::PopCp, // 7: backtracked, so consume a character
            Op::AdvanceCpAndGoto(1, 11),
            Op::PopBt, // 9
            Op::Fail,  // 10
            Op::Goto(2),
            Op::SetRegToCp(1, 1), // 12
            Op::Succeed,
        ];
        let subject: Vec<u16> = "ababc".encode_utf16().collect();
        assert_eq!(
            run(ops, 2, true, &subject, 1),
            (REGEX_STATUS_SUCCESS, vec![1, 5])
        );
    }

    #[test]
    fn position_bounds() {
        for (end_ok, last) in [(false, 2), (true, 3)] {
            for off in -3..=5 {
                let op = Op::CheckPosition(Bound { off, end_ok }, arm(1));
                let inside = taken(op, 1, false, &[97; 3], 1).0 == 0;
                assert_eq!(inside, (0..=last).contains(&(1 + off)), "{off} {end_ok}");
            }
        }
    }

    #[test]
    fn registers_are_cleared() {
        let ops = vec![
            Op::SetReg(0, 5),
            Op::SetReg(1, 6),
            Op::SetReg(2, 7),
            Op::SetReg(3, 8),
            Op::ClearRegs(1, 2),
            Op::Succeed,
        ];
        assert_eq!(run(ops, 4, false, &[], 0).1, [5, -1, -1, 8]);
    }
}
