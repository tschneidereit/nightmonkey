//! Decoder for Firefox 153's irregexp bytecode. The opcodes, operand types and
//! offsets are generated from `runtime/NightRegExpBytecodes.h`, which the
//! runtime checks against the engine's own definitions.

use super::insn::{
    rd16, rd32, rd_table, Bound, CharClass, Masked, Op, SkipMasked, SkipMasked3, SkipTest,
};

include!(concat!(env!("OUT_DIR"), "/regexp_bytecodes.rs"));

/// The interpreter sets all registers to -1 before a match.
pub const INIT_ALL_REGISTERS: bool = true;

/// Whether the entry and backward jumps go through the backtrack dispatcher
/// (`Ctx::route_back`).
pub const ROUTE_BACK: bool = true;

/// The operands of the instruction at `off`, read by their type.
struct Operands<'a> {
    bc: &'a [u8],
    off: usize,
    layout: &'static [(OperandType, usize)],
}

impl Operands<'_> {
    fn at(&self, n: usize) -> (OperandType, usize) {
        let (ty, offset) = self.layout[n];
        (ty, self.off + offset)
    }

    /// An unsigned operand.
    fn u(&self, n: usize) -> u32 {
        match self.at(n) {
            (OperandType::Char | OperandType::Register, at) => rd16(self.bc, at),
            (OperandType::Uint32, at) => rd32(self.bc, at),
            (OperandType::StandardCharacterSet, at) => u32::from(self.bc[at]),
            (ty, _) => unreachable!("{ty:?} is not an unsigned operand"),
        }
    }

    /// A signed operand.
    fn i(&self, n: usize) -> i32 {
        match self.at(n) {
            (OperandType::Offset | OperandType::Int16, at) => {
                i32::from(rd16(self.bc, at) as u16 as i16)
            }
            (OperandType::Int32, at) => rd32(self.bc, at) as i32,
            (ty, _) => unreachable!("{ty:?} is not a signed operand"),
        }
    }

    /// A jump target.
    fn to(&self, n: usize) -> u32 {
        match self.at(n) {
            (OperandType::JumpTarget, at) => rd32(self.bc, at),
            (ty, _) => unreachable!("{ty:?} is not a jump target"),
        }
    }

    fn table(&self, n: usize) -> [u8; 16] {
        match self.at(n) {
            (OperandType::BitTable, at) => rd_table(self.bc, at),
            (ty, _) => unreachable!("{ty:?} is not a bit table"),
        }
    }

    fn masked(&self, value: usize, mask: usize) -> Masked {
        Masked {
            value: self.u(value),
            mask: self.u(mask),
        }
    }
}

/// Decode the instruction at `off`, whose first 4 bytes are in bounds. Returns
/// it with its size.
pub fn decode(bc: &[u8], off: usize) -> Result<(Op, usize), String> {
    let op = bc[off];
    let Some(&(size, layout)) = BYTECODES.get(usize::from(op)) else {
        return Err(format!("invalid opcode {op} at {off}"));
    };
    if off + size > bc.len() {
        return Err("instruction overruns buffer".to_string());
    }
    let o = Operands { bc, off, layout };
    let check = |mask: Option<u32>, jump_if_eq, to| Op::Check {
        value: o.u(0),
        minus: 0,
        mask,
        jump_if_eq,
        to,
    };
    let load = |chars, oob| Op::Load {
        chars,
        off: o.i(0),
        oob,
    };
    let bound = |n| Bound {
        off: o.i(n),
        end_ok: false,
    };
    let backref = |no_case, unicode, backward| Op::BackRef {
        reg: o.u(0),
        no_case,
        unicode,
        backward,
        to: o.to(1),
    };
    let skip = |bound_op, test, on_match| Op::Skip {
        off: o.i(0),
        advance: o.i(1),
        bound: bound(bound_op),
        test,
        on_match: o.to(on_match),
        on_no_match: o.to(on_match + 1),
    };
    let decoded = match op {
        BREAK => Op::Break,
        PUSH_CURRENT_POSITION => Op::PushCp,
        PUSH_BACKTRACK => Op::PushBt(o.to(0)),
        WRITE_CURRENT_POSITION_TO_REGISTER => Op::SetRegToCp(o.u(0), o.i(1)),
        READ_CURRENT_POSITION_FROM_REGISTER => Op::SetCpToReg(o.u(0)),
        WRITE_STACK_POINTER_TO_REGISTER => Op::SetRegToSp(o.u(0)),
        READ_STACK_POINTER_FROM_REGISTER => Op::SetSpToReg(o.u(0)),
        SET_REGISTER => Op::SetReg(o.u(0), o.i(1)),
        CLEAR_REGISTERS => Op::ClearRegs(o.u(0), o.u(1)),
        ADVANCE_REGISTER => Op::AdvanceReg(o.u(0), o.i(1)),
        POP_CURRENT_POSITION => Op::PopCp,
        // The interpreter ignores the `stack_check` operand.
        PUSH_REGISTER => Op::PushReg(o.u(0)),
        POP_REGISTER => Op::PopReg(o.u(0)),
        FAIL => Op::Fail,
        SUCCEED => Op::Succeed,
        ADVANCE_CURRENT_POSITION => Op::AdvanceCp(o.i(0)),
        GO_TO => Op::Goto(o.to(0)),
        LOAD_CURRENT_CHARACTER => load(1, Some(o.to(1))),
        CHECK_POSITION => Op::CheckPosition(bound(0), o.to(1)),
        CHECK_SPECIAL_CLASS_RANGES => {
            let class = match o.u(0) as u8 {
                b's' => CharClass::Latin1Whitespace,
                b'w' => CharClass::Word,
                b'W' => CharClass::Not(&CharClass::Word),
                b'd' => CharClass::Digit,
                b'D' => CharClass::Not(&CharClass::Digit),
                b'n' => CharClass::LineTerminator,
                b'.' => CharClass::Not(&CharClass::LineTerminator),
                b'*' => CharClass::Everything,
                c => return Err(format!("unsupported character class {c}")),
            };
            Op::CheckClass(class, o.to(1))
        }
        CHECK_CHARACTER => check(None, true, o.to(1)),
        CHECK_NOT_CHARACTER => check(None, false, o.to(1)),
        CHECK_CHARACTER_AFTER_AND => check(Some(o.u(1)), true, o.to(2)),
        CHECK_NOT_CHARACTER_AFTER_AND => check(Some(o.u(1)), false, o.to(2)),
        CHECK_NOT_CHARACTER_AFTER_MINUS_AND => Op::Check {
            value: o.u(0),
            minus: o.u(1),
            mask: Some(o.u(2)),
            jump_if_eq: false,
            to: o.to(3),
        },
        CHECK_CHARACTER_IN_RANGE | CHECK_CHARACTER_NOT_IN_RANGE => Op::CheckRange {
            from: o.u(0),
            until: o.u(1),
            jump_if_in: op == CHECK_CHARACTER_IN_RANGE,
            to: o.to(2),
        },
        CHECK_CHARACTER_L_T => Op::CheckLt(o.u(0), o.to(1)),
        CHECK_CHARACTER_G_T => Op::CheckGt(o.u(0), o.to(1)),
        IF_REGISTER_L_T => Op::RegLt(o.u(0), o.i(1), o.to(2)),
        IF_REGISTER_G_E => Op::RegGe(o.u(0), o.i(1), o.to(2)),
        IF_REGISTER_EQ_POS => Op::RegEqPos(o.u(0), o.to(1)),
        CHECK_AT_START => Op::CheckAtStart(o.i(0), o.to(1)),
        CHECK_NOT_AT_START => Op::CheckNotAtStart(o.i(0), o.to(1)),
        CHECK_FIXED_LENGTH_LOOP => Op::CheckFixedLength(o.to(0)),
        SET_CURRENT_POSITION_FROM_END => Op::SetCpFromEnd(o.i(0)),
        // The return code is only used with a backtrack limit, which
        // SpiderMonkey doesn't set.
        BACKTRACK => Op::PopBt,
        LOAD_CURRENT_CHARACTER_UNCHECKED => load(1, None),
        CHECK_BIT_IN_TABLE => Op::CheckBitInTable(o.table(1), o.to(0)),
        LOAD2_CURRENT_CHARS => load(2, Some(o.to(1))),
        LOAD2_CURRENT_CHARS_UNCHECKED => load(2, None),
        LOAD4_CURRENT_CHARS => load(4, Some(o.to(1))),
        LOAD4_CURRENT_CHARS_UNCHECKED => load(4, None),
        CHECK4_CHARS => check(None, true, o.to(1)),
        CHECK_NOT4_CHARS => check(None, false, o.to(1)),
        AND_CHECK4_CHARS => check(Some(o.u(1)), true, o.to(2)),
        AND_CHECK_NOT4_CHARS => check(Some(o.u(1)), false, o.to(2)),
        ADVANCE_CP_AND_GOTO => Op::AdvanceCpAndGoto(o.i(0), o.to(1)),
        CHECK_NOT_BACK_REF => backref(false, false, false),
        CHECK_NOT_BACK_REF_NO_CASE => backref(true, false, false),
        CHECK_NOT_BACK_REF_NO_CASE_UNICODE => backref(true, true, false),
        CHECK_NOT_BACK_REF_BACKWARD => backref(false, false, true),
        CHECK_NOT_BACK_REF_NO_CASE_BACKWARD => backref(true, false, true),
        CHECK_NOT_BACK_REF_NO_CASE_UNICODE_BACKWARD => backref(true, true, true),
        SKIP_UNTIL_BIT_IN_TABLE => skip(0, SkipTest::BitInTable(o.table(2)), 3),
        SKIP_UNTIL_CHAR_AND => {
            let test = SkipTest::CharAnd {
                value: o.u(2),
                mask: o.u(3),
            };
            skip(4, test, 5)
        }
        SKIP_UNTIL_CHAR => skip(0, SkipTest::Char(o.u(2)), 3),
        SKIP_UNTIL_CHAR_POS_CHECKED => skip(3, SkipTest::Char(o.u(2)), 4),
        SKIP_UNTIL_CHAR_OR_CHAR => skip(0, SkipTest::CharOrChar(o.u(2), o.u(3)), 4),
        SKIP_UNTIL_GT_OR_NOT_BIT_IN_TABLE => {
            skip(0, SkipTest::GtOrNotBitInTable(o.u(2), o.table(3)), 4)
        }
        SKIP_UNTIL_ONE_OF_MASKED => Op::SkipMasked(Box::new(SkipMasked {
            off: o.i(0),
            advance: o.i(1),
            both: o.masked(2, 3),
            max_off: o.i(4),
            first: (o.masked(5, 6), o.to(9)),
            second: (o.masked(7, 8), o.to(10)),
            on_failure: o.to(11),
        })),
        SKIP_UNTIL_ONE_OF_MASKED3 => Op::SkipMasked3(Box::new(SkipMasked3 {
            table_off: o.i(0),
            table_advance: o.i(1),
            table: o.table(2),
            check_off: o.i(3),
            on_failure: o.to(4),
            pre_off: o.i(5),
            pre: o.masked(6, 7),
            advance: o.i(8),
            off: o.i(9),
            tests: [
                (o.masked(10, 11), o.to(12)),
                (o.masked(13, 14), o.to(15)),
                (o.masked(16, 17), o.to(18)),
            ],
        })),
        _ => return Err(format!("unhandled opcode {op}")),
    };
    Ok((decoded, size))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(words: &[u32]) -> Vec<u8> {
        words.iter().flat_map(|w| w.to_le_bytes()).collect()
    }

    /// Hand-encoded instructions, one for each kind of operand and packing.
    #[test]
    fn decodes_operands() {
        let op = |code: u8, high: u32| u32::from(code) | high << 16;
        let class = |c: u8| u32::from(CHECK_SPECIAL_CLASS_RANGES) | u32::from(c) << 8;
        let table: [u8; 16] = std::array::from_fn(|i| i as u8);
        let cases: [(&[u32], Op); 7] = [
            (&[op(WRITE_CURRENT_POSITION_TO_REGISTER, 5), 0xFFFE], Op::SetRegToCp(5, -2)),
            // The `stack_check` flag doesn't matter.
            (&[op(PUSH_REGISTER, 3), 1], Op::PushReg(3)),
            (&[op(LOAD_CURRENT_CHARACTER, 0xFFFF), 8], Op::Load { chars: 1, off: -1, oob: Some(8) }),
            (&[class(b'W'), 12], Op::CheckClass(CharClass::Not(&CharClass::Word), 12)),
            (
                &[op(CHECK_NOT_CHARACTER_AFTER_MINUS_AND, 0x61), 0xFFDF_0020, 16],
                Op::Check { value: 0x61, minus: 0x20, mask: Some(0xFFDF), jump_if_eq: false, to: 16 },
            ),
            (
                &[op(CHECK_BIT_IN_TABLE, 0), 20, 0x03020100, 0x07060504, 0x0B0A0908, 0x0F0E0D0C],
                Op::CheckBitInTable(table, 20),
            ),
            (
                &[op(SKIP_UNTIL_CHAR_AND, 2), 0x0061_0001, 0xFFDF, 3, 24, 28],
                Op::Skip {
                    off: 2,
                    advance: 1,
                    bound: Bound { off: 3, end_ok: false },
                    test: SkipTest::CharAnd { value: 0x61, mask: 0xFFDF },
                    on_match: 24,
                    on_no_match: 28,
                },
            ),
        ];
        for (bytes, want) in cases {
            let bytes = words(bytes);
            assert_eq!(decode(&bytes, 0), Ok((want, bytes.len())));
        }
        // An unknown opcode, a truncated instruction, and a class that the
        // engine's interpreter doesn't have.
        for bytes in [&[BYTECODES.len() as u32][..], &[op(PUSH_BACKTRACK, 0)], &[class(b'S'), 4]] {
            assert!(decode(&words(bytes), 0).is_err());
        }
    }

    /// Every opcode decodes, and its targets are its `JumpTarget` operands.
    #[test]
    fn decodes_every_opcode() {
        for (op, &(size, layout)) in BYTECODES.iter().enumerate() {
            let mut bc = vec![0; size];
            bc[0] = op as u8;
            let mut targets = vec![];
            for (n, &(ty, at)) in layout.iter().enumerate() {
                match ty {
                    OperandType::JumpTarget => {
                        bc[at..at + 4].copy_from_slice(&(n as u32 + 1).to_le_bytes());
                        targets.push(n as u32 + 1);
                    }
                    OperandType::StandardCharacterSet => bc[at] = b'w',
                    _ => {}
                }
            }
            let (decoded, len) = decode(&bc, 0).unwrap();
            assert_eq!(len, size, "{decoded:?}");
            let mut got = decoded.targets();
            got.sort_unstable();
            assert_eq!(got, targets, "{decoded:?}");
        }
    }
}
