//! A decoded irregexp instruction, independent of the engine version. The
//! operands have the values that the engine's interpreter reads: jump targets
//! are absolute byte offsets, and offsets are in characters, relative to the
//! current position.

#[derive(Clone, Debug, PartialEq, Eq)]
#[allow(dead_code)] // Each version decodes to a subset.
pub enum Op {
    Break,
    PushCp,
    PushBt(u32),
    PushReg(u32),
    SetReg(u32, i32),
    /// Set the registers in the inclusive range to -1.
    ClearRegs(u32, u32),
    AdvanceReg(u32, i32),
    SetRegToCp(u32, i32),
    SetCpToReg(u32),
    SetRegToSp(u32),
    SetSpToReg(u32),
    PopCp,
    PopReg(u32),
    PopBt,
    Fail,
    Succeed,
    AdvanceCp(i32),
    Goto(u32),
    AdvanceCpAndGoto(i32, u32),
    /// If the position is equal to the top of the backtrack stack, pop it and
    /// jump.
    CheckFixedLength(u32),
    /// Load 1, 2 or 4 characters. With `oob`, jump there if they aren't all in
    /// the subject.
    Load {
        chars: u32,
        off: i32,
        oob: Option<u32>,
    },
    /// Compare `(current_char - minus) & mask` with `value`, and jump if they
    /// are equal (`jump_if_eq`) or different.
    Check {
        value: u32,
        minus: u32,
        mask: Option<u32>,
        jump_if_eq: bool,
        to: u32,
    },
    /// Check for the inclusive range, and jump if `current_char` is in it
    /// (`jump_if_in`) or not.
    CheckRange {
        from: u32,
        until: u32,
        jump_if_in: bool,
        to: u32,
    },
    CheckLt(u32, u32),
    CheckGt(u32, u32),
    CheckBitInTable([u8; 16], u32),
    /// Jump unless `current_char` is in the class.
    CheckClass(CharClass, u32),
    RegLt(u32, i32, u32),
    RegGe(u32, i32, u32),
    RegEqPos(u32, u32),
    /// Jump if the registers are different.
    RegsNotEqual(u32, u32, u32),
    /// Jump if the position plus the offset is 0.
    CheckAtStart(i32, u32),
    CheckNotAtStart(i32, u32),
    SetCpFromEnd(i32),
    /// Jump if the bound doesn't hold.
    CheckPosition(Bound, u32),
    BackRef {
        reg: u32,
        no_case: bool,
        unicode: bool,
        backward: bool,
        to: u32,
    },
    /// While `bound` holds, load the character at `off`. If it passes `test`,
    /// jump to `on_match`, else advance. Jump to `on_no_match` once `bound`
    /// doesn't hold.
    Skip {
        off: i32,
        advance: i32,
        bound: Bound,
        test: SkipTest,
        on_match: u32,
        on_no_match: u32,
    },
    SkipMasked(Box<SkipMasked>),
    SkipMasked3(Box<SkipMasked3>),
}

/// Whether the position plus `off` is in the subject. With `end_ok`, the end of
/// the subject counts too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    pub off: i32,
    pub end_ok: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)]
pub enum CharClass {
    /// Latin-1 whitespace. The engine doesn't use it for two-byte subjects.
    Latin1Whitespace,
    Word,
    Digit,
    LineTerminator,
    Not(&'static CharClass),
    Everything,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SkipTest {
    Char(u32),
    CharAnd { value: u32, mask: u32 },
    CharOrChar(u32, u32),
    BitInTable([u8; 16]),
    GtOrNotBitInTable(u32, [u8; 16]),
}

/// `(current_char & mask) == value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Masked {
    pub value: u32,
    pub mask: u32,
}

/// `SkipUntilOneOfMasked`: while the position plus `max_off` is in the subject,
/// load 4 characters at `off`. If `both` and then `first` or `second` match,
/// jump to the corresponding target, else advance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkipMasked {
    pub off: i32,
    pub advance: i32,
    pub max_off: i32,
    pub both: Masked,
    pub first: (Masked, u32),
    pub second: (Masked, u32),
    pub on_failure: u32,
}

/// `SkipUntilOneOfMasked3`. Repeat:
/// - Skip by `table_advance` until the character at `table_off` is in `table`
///   or out of bounds.
/// - If the position plus `check_off` isn't in the subject, jump to
///   `on_failure`.
/// - If the 4 characters at `pre_off` match `pre`, and the 4 characters at
///   `off` are in the subject and match one of `tests`, jump to its target.
/// - Advance by `advance`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SkipMasked3 {
    pub table: [u8; 16],
    pub table_off: i32,
    pub table_advance: i32,
    pub check_off: i32,
    pub on_failure: u32,
    pub pre_off: i32,
    pub pre: Masked,
    pub off: i32,
    pub tests: [(Masked, u32); 3],
    pub advance: i32,
}

impl Op {
    /// The offsets this instruction may jump to, or push in the case of
    /// `PushBt`.
    pub fn targets(&self) -> Vec<u32> {
        match *self {
            Op::PushBt(to)
            | Op::Goto(to)
            | Op::AdvanceCpAndGoto(_, to)
            | Op::CheckFixedLength(to)
            | Op::Check { to, .. }
            | Op::CheckRange { to, .. }
            | Op::CheckLt(_, to)
            | Op::CheckGt(_, to)
            | Op::CheckBitInTable(_, to)
            | Op::CheckClass(_, to)
            | Op::RegLt(_, _, to)
            | Op::RegGe(_, _, to)
            | Op::RegEqPos(_, to)
            | Op::RegsNotEqual(_, _, to)
            | Op::CheckAtStart(_, to)
            | Op::CheckNotAtStart(_, to)
            | Op::CheckPosition(_, to)
            | Op::BackRef { to, .. } => vec![to],
            Op::Load { oob, .. } => oob.into_iter().collect(),
            Op::Skip {
                on_match,
                on_no_match,
                ..
            } => vec![on_match, on_no_match],
            Op::SkipMasked(ref s) => vec![s.first.1, s.second.1, s.on_failure],
            Op::SkipMasked3(ref s) => {
                let mut to = vec![s.on_failure];
                to.extend(s.tests.iter().map(|t| t.1));
                to
            }
            Op::Break
            | Op::PushCp
            | Op::PushReg(..)
            | Op::SetReg(..)
            | Op::ClearRegs(..)
            | Op::AdvanceReg(..)
            | Op::SetRegToCp(..)
            | Op::SetCpToReg(..)
            | Op::SetRegToSp(..)
            | Op::SetSpToReg(..)
            | Op::PopCp
            | Op::PopReg(..)
            | Op::PopBt
            | Op::Fail
            | Op::Succeed
            | Op::AdvanceCp(..)
            | Op::SetCpFromEnd(..) => vec![],
        }
    }

    /// Whether the next instruction is only reachable by a jump.
    pub fn is_unconditional(&self) -> bool {
        matches!(
            self,
            Op::Break
                | Op::PopBt
                | Op::Fail
                | Op::Succeed
                | Op::Goto(..)
                | Op::AdvanceCpAndGoto(..)
                | Op::Skip { .. }
                | Op::SkipMasked(..)
                | Op::SkipMasked3(..)
        )
    }
}

pub fn rd16(bc: &[u8], off: usize) -> u32 {
    u16::from_le_bytes([bc[off], bc[off + 1]]) as u32
}

pub fn rd32(bc: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bc[off], bc[off + 1], bc[off + 2], bc[off + 3]])
}

pub fn rd_table(bc: &[u8], off: usize) -> [u8; 16] {
    bc[off..off + 16].try_into().unwrap()
}
