//! Decoder for Firefox 147's irregexp bytecode: an opcode byte with a packed
//! 24-bit operand, followed by further operands.

use super::insn::{rd16, rd32, rd_table, Bound, Op, SkipTest};

/// The interpreter only initializes the output registers.
pub const INIT_ALL_REGISTERS: bool = false;

/// Whether the entry and backward jumps go through the backtrack dispatcher
/// (`Ctx::route_back`).
pub const ROUTE_BACK: bool = false;

// Bytecode opcodes (regexp-bytecodes.h BYTECODE_ITERATOR).
const BC_BREAK: u8 = 0;
const BC_PUSH_CP: u8 = 1;
const BC_PUSH_BT: u8 = 2;
const BC_SET_REGISTER_TO_CP: u8 = 3;
const BC_SET_CP_TO_REGISTER: u8 = 4;
const BC_SET_REGISTER_TO_SP: u8 = 5;
const BC_SET_SP_TO_REGISTER: u8 = 6;
const BC_SET_REGISTER: u8 = 7;
const BC_ADVANCE_REGISTER: u8 = 8;
const BC_POP_CP: u8 = 9;
const BC_POP_BT: u8 = 10;
const BC_POP_REGISTER: u8 = 11;
const BC_FAIL: u8 = 12;
const BC_SUCCEED: u8 = 13;
const BC_ADVANCE_CP: u8 = 14;
const BC_GOTO: u8 = 15;
const BC_LOAD_CURRENT_CHAR: u8 = 16;
const BC_CHECK_CHAR: u8 = 17;
const BC_CHECK_NOT_CHAR: u8 = 18;
const BC_AND_CHECK_CHAR: u8 = 19;
const BC_AND_CHECK_NOT_CHAR: u8 = 20;
const BC_MINUS_AND_CHECK_NOT_CHAR: u8 = 21;
const BC_CHECK_CHAR_IN_RANGE: u8 = 22;
const BC_CHECK_CHAR_NOT_IN_RANGE: u8 = 23;
const BC_CHECK_LT: u8 = 24;
const BC_CHECK_GT: u8 = 25;
const BC_CHECK_NOT_BACK_REF: u8 = 26;
const BC_CHECK_NOT_BACK_REF_NO_CASE: u8 = 27;
const BC_CHECK_NOT_BACK_REF_NO_CASE_UNICODE: u8 = 28;
const BC_CHECK_NOT_BACK_REF_BACKWARD: u8 = 29;
const BC_CHECK_NOT_BACK_REF_NO_CASE_BACKWARD: u8 = 30;
const BC_CHECK_NOT_BACK_REF_NO_CASE_UNICODE_BACKWARD: u8 = 31;
const BC_CHECK_NOT_REGS_EQUAL: u8 = 32;
const BC_CHECK_REGISTER_LT: u8 = 33;
const BC_CHECK_REGISTER_GE: u8 = 34;
const BC_CHECK_REGISTER_EQ_POS: u8 = 35;
const BC_CHECK_AT_START: u8 = 36;
const BC_CHECK_NOT_AT_START: u8 = 37;
const BC_CHECK_FIXED_LENGTH: u8 = 38;
const BC_SET_CURRENT_POSITION_FROM_END: u8 = 39;
const BC_PUSH_REGISTER: u8 = 40;
const BC_LOAD_CURRENT_CHAR_UNCHECKED: u8 = 41;
const BC_CHECK_BIT_IN_TABLE: u8 = 42;
const BC_LOAD_2_CURRENT_CHARS: u8 = 43;
const BC_LOAD_2_CURRENT_CHARS_UNCHECKED: u8 = 44;
const BC_LOAD_4_CURRENT_CHARS: u8 = 45;
const BC_LOAD_4_CURRENT_CHARS_UNCHECKED: u8 = 46;
const BC_CHECK_4_CHARS: u8 = 47;
const BC_CHECK_NOT_4_CHARS: u8 = 48;
const BC_AND_CHECK_4_CHARS: u8 = 49;
const BC_AND_CHECK_NOT_4_CHARS: u8 = 50;
const BC_ADVANCE_CP_AND_GOTO: u8 = 51;
const BC_CHECK_CURRENT_POSITION: u8 = 52;
const BC_SKIP_UNTIL_BIT_IN_TABLE: u8 = 53;
const BC_SKIP_UNTIL_CHAR_AND: u8 = 54;
const BC_SKIP_UNTIL_CHAR: u8 = 55;
const BC_SKIP_UNTIL_CHAR_POS_CHECKED: u8 = 56;
const BC_SKIP_UNTIL_CHAR_OR_CHAR: u8 = 57;
const BC_SKIP_UNTIL_GT_OR_NOT_BIT_IN_TABLE: u8 = 58;

const BC_COUNT: u8 = 59;

const BC_LENGTHS: [usize; BC_COUNT as usize] = [
    4,  // BREAK
    4,  // PUSH_CP
    8,  // PUSH_BT
    8,  // SET_REGISTER_TO_CP
    4,  // SET_CP_TO_REGISTER
    4,  // SET_REGISTER_TO_SP
    4,  // SET_SP_TO_REGISTER
    8,  // SET_REGISTER
    8,  // ADVANCE_REGISTER
    4,  // POP_CP
    4,  // POP_BT
    4,  // POP_REGISTER
    4,  // FAIL
    4,  // SUCCEED
    4,  // ADVANCE_CP
    8,  // GOTO
    8,  // LOAD_CURRENT_CHAR
    8,  // CHECK_CHAR
    8,  // CHECK_NOT_CHAR
    12, // AND_CHECK_CHAR
    12, // AND_CHECK_NOT_CHAR
    12, // MINUS_AND_CHECK_NOT_CHAR
    12, // CHECK_CHAR_IN_RANGE
    12, // CHECK_CHAR_NOT_IN_RANGE
    8,  // CHECK_LT
    8,  // CHECK_GT
    8,  // CHECK_NOT_BACK_REF
    8,  // CHECK_NOT_BACK_REF_NO_CASE
    8,  // CHECK_NOT_BACK_REF_NO_CASE_UNICODE
    8,  // CHECK_NOT_BACK_REF_BACKWARD
    8,  // CHECK_NOT_BACK_REF_NO_CASE_BACKWARD
    8,  // CHECK_NOT_BACK_REF_NO_CASE_UNICODE_BACKWARD
    12, // CHECK_NOT_REGS_EQUAL
    12, // CHECK_REGISTER_LT
    12, // CHECK_REGISTER_GE
    8,  // CHECK_REGISTER_EQ_POS
    8,  // CHECK_AT_START
    8,  // CHECK_NOT_AT_START
    8,  // CHECK_FIXED_LENGTH
    4,  // SET_CURRENT_POSITION_FROM_END
    4,  // PUSH_REGISTER
    4,  // LOAD_CURRENT_CHAR_UNCHECKED
    24, // CHECK_BIT_IN_TABLE
    8,  // LOAD_2_CURRENT_CHARS
    4,  // LOAD_2_CURRENT_CHARS_UNCHECKED
    8,  // LOAD_4_CURRENT_CHARS
    4,  // LOAD_4_CURRENT_CHARS_UNCHECKED
    12, // CHECK_4_CHARS
    12, // CHECK_NOT_4_CHARS
    16, // AND_CHECK_4_CHARS
    16, // AND_CHECK_NOT_4_CHARS
    8,  // ADVANCE_CP_AND_GOTO
    8,  // CHECK_CURRENT_POSITION
    32, // SKIP_UNTIL_BIT_IN_TABLE
    24, // SKIP_UNTIL_CHAR_AND
    16, // SKIP_UNTIL_CHAR
    20, // SKIP_UNTIL_CHAR_POS_CHECKED
    20, // SKIP_UNTIL_CHAR_OR_CHAR
    32, // SKIP_UNTIL_GT_OR_NOT_BIT_IN_TABLE
];

fn packed_s(w0: u32) -> i32 {
    (w0 as i32) >> 8
}
fn packed_u(w0: u32) -> u32 {
    w0 >> 8
}
fn rd16s(bc: &[u8], off: usize) -> i32 {
    rd16(bc, off) as u16 as i16 as i32
}

/// Decode the instruction at `off`, whose first 4 bytes are in bounds. Returns
/// it with its size.
pub fn decode(bc: &[u8], off: usize) -> Result<(Op, usize), String> {
    let w0 = rd32(bc, off);
    let op = (w0 & 0xff) as u8;
    if op >= BC_COUNT {
        return Err(format!("invalid opcode {} at {}", op, off));
    }
    let len = BC_LENGTHS[op as usize];
    if off + len > bc.len() {
        return Err("instruction overruns buffer".to_string());
    }
    let u = packed_u(w0);
    let s = packed_s(w0);
    let w = |k: usize| rd32(bc, off + k);
    let check = |value, mask, jump_if_eq, to| Op::Check {
        value,
        minus: 0,
        mask,
        jump_if_eq,
        to,
    };
    let load = |chars, oob| Op::Load { chars, off: s, oob };
    let in_bounds = Bound {
        off: s,
        end_ok: false,
    };
    let backref = |no_case, unicode, backward| Op::BackRef {
        reg: u,
        no_case,
        unicode,
        backward,
        to: w(4),
    };
    let decoded = match op {
        BC_BREAK => Op::Break,
        BC_PUSH_CP => Op::PushCp,
        BC_PUSH_BT => Op::PushBt(w(4)),
        BC_PUSH_REGISTER => Op::PushReg(u),
        BC_SET_REGISTER => Op::SetReg(u, w(4) as i32),
        BC_ADVANCE_REGISTER => Op::AdvanceReg(u, w(4) as i32),
        BC_SET_REGISTER_TO_CP => Op::SetRegToCp(u, w(4) as i32),
        BC_SET_CP_TO_REGISTER => Op::SetCpToReg(u),
        BC_SET_REGISTER_TO_SP => Op::SetRegToSp(u),
        BC_SET_SP_TO_REGISTER => Op::SetSpToReg(u),
        BC_POP_CP => Op::PopCp,
        BC_POP_REGISTER => Op::PopReg(u),
        BC_POP_BT => Op::PopBt,
        BC_FAIL => Op::Fail,
        BC_SUCCEED => Op::Succeed,
        BC_ADVANCE_CP => Op::AdvanceCp(s),
        BC_GOTO => Op::Goto(w(4)),
        BC_ADVANCE_CP_AND_GOTO => Op::AdvanceCpAndGoto(s, w(4)),
        BC_CHECK_FIXED_LENGTH => Op::CheckFixedLength(w(4)),
        BC_LOAD_CURRENT_CHAR => load(1, Some(w(4))),
        BC_LOAD_CURRENT_CHAR_UNCHECKED => load(1, None),
        BC_LOAD_2_CURRENT_CHARS => load(2, Some(w(4))),
        BC_LOAD_2_CURRENT_CHARS_UNCHECKED => load(2, None),
        BC_LOAD_4_CURRENT_CHARS => load(4, Some(w(4))),
        BC_LOAD_4_CURRENT_CHARS_UNCHECKED => load(4, None),
        BC_CHECK_CHAR | BC_CHECK_NOT_CHAR => check(u, None, op == BC_CHECK_CHAR, w(4)),
        BC_CHECK_4_CHARS | BC_CHECK_NOT_4_CHARS => check(w(4), None, op == BC_CHECK_4_CHARS, w(8)),
        BC_AND_CHECK_CHAR | BC_AND_CHECK_NOT_CHAR => {
            check(u, Some(w(4)), op == BC_AND_CHECK_CHAR, w(8))
        }
        BC_AND_CHECK_4_CHARS | BC_AND_CHECK_NOT_4_CHARS => {
            check(w(4), Some(w(8)), op == BC_AND_CHECK_4_CHARS, w(12))
        }
        BC_MINUS_AND_CHECK_NOT_CHAR => Op::Check {
            value: u,
            minus: rd16(bc, off + 4),
            mask: Some(rd16(bc, off + 6)),
            jump_if_eq: false,
            to: w(8),
        },
        BC_CHECK_CHAR_IN_RANGE | BC_CHECK_CHAR_NOT_IN_RANGE => Op::CheckRange {
            from: rd16(bc, off + 4),
            until: rd16(bc, off + 6),
            jump_if_in: op == BC_CHECK_CHAR_IN_RANGE,
            to: w(8),
        },
        BC_CHECK_BIT_IN_TABLE => Op::CheckBitInTable(rd_table(bc, off + 8), w(4)),
        BC_CHECK_LT => Op::CheckLt(u, w(4)),
        BC_CHECK_GT => Op::CheckGt(u, w(4)),
        BC_CHECK_REGISTER_LT => Op::RegLt(u, w(4) as i32, w(8)),
        BC_CHECK_REGISTER_GE => Op::RegGe(u, w(4) as i32, w(8)),
        BC_CHECK_REGISTER_EQ_POS => Op::RegEqPos(u, w(4)),
        BC_CHECK_NOT_REGS_EQUAL => Op::RegsNotEqual(u, w(4), w(8)),
        BC_CHECK_AT_START => Op::CheckAtStart(s, w(4)),
        BC_CHECK_NOT_AT_START => Op::CheckNotAtStart(s, w(4)),
        BC_SET_CURRENT_POSITION_FROM_END => Op::SetCpFromEnd(u as i32),
        BC_CHECK_CURRENT_POSITION => Op::CheckPosition(
            Bound {
                off: s,
                end_ok: true,
            },
            w(4),
        ),
        BC_CHECK_NOT_BACK_REF => backref(false, false, false),
        BC_CHECK_NOT_BACK_REF_BACKWARD => backref(false, false, true),
        BC_CHECK_NOT_BACK_REF_NO_CASE => backref(true, false, false),
        BC_CHECK_NOT_BACK_REF_NO_CASE_UNICODE => backref(true, true, false),
        BC_CHECK_NOT_BACK_REF_NO_CASE_BACKWARD => backref(true, false, true),
        BC_CHECK_NOT_BACK_REF_NO_CASE_UNICODE_BACKWARD => backref(true, true, true),
        BC_SKIP_UNTIL_CHAR => Op::Skip {
            off: s,
            advance: rd16s(bc, off + 4),
            bound: in_bounds,
            test: SkipTest::Char(rd16(bc, off + 6)),
            on_match: w(8),
            on_no_match: w(12),
        },
        BC_SKIP_UNTIL_CHAR_AND => Op::Skip {
            off: s,
            advance: rd16s(bc, off + 4),
            bound: Bound {
                off: w(12) as i32,
                end_ok: true,
            },
            test: SkipTest::CharAnd {
                value: rd16(bc, off + 6),
                mask: w(8),
            },
            on_match: w(16),
            on_no_match: w(20),
        },
        BC_SKIP_UNTIL_CHAR_POS_CHECKED => Op::Skip {
            off: s,
            advance: rd16s(bc, off + 4),
            bound: Bound {
                off: w(8) as i32,
                end_ok: true,
            },
            test: SkipTest::Char(rd16(bc, off + 6)),
            on_match: w(12),
            on_no_match: w(16),
        },
        BC_SKIP_UNTIL_CHAR_OR_CHAR => Op::Skip {
            off: s,
            advance: w(4) as i32,
            bound: in_bounds,
            test: SkipTest::CharOrChar(rd16(bc, off + 8), rd16(bc, off + 10)),
            on_match: w(12),
            on_no_match: w(16),
        },
        BC_SKIP_UNTIL_BIT_IN_TABLE => Op::Skip {
            off: s,
            advance: w(4) as i32,
            bound: in_bounds,
            test: SkipTest::BitInTable(rd_table(bc, off + 8)),
            on_match: w(24),
            on_no_match: w(28),
        },
        BC_SKIP_UNTIL_GT_OR_NOT_BIT_IN_TABLE => Op::Skip {
            off: s,
            advance: rd16s(bc, off + 4),
            bound: in_bounds,
            test: SkipTest::GtOrNotBitInTable(rd16(bc, off + 6), rd_table(bc, off + 8)),
            on_match: w(24),
            on_no_match: w(28),
        },
        _ => return Err(format!("unhandled opcode {}", op)),
    };
    Ok((decoded, len))
}
