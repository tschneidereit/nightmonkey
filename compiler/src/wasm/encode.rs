//! Encodes function bodies as soon as they are translated, because their IR
//! takes about 40 times the memory of the code.
//!
//! Some immediates are only known once all scripts are translated: addresses
//! in regions whose sizes depend on all bodies, and the functions that direct
//! calls target. These are patched in the encoded bodies.

use rustc_hash::FxHashMap as HashMap;
use waffle::wasmparser::{BinaryReader, FunctionBody as BodyReader, Operator as Op};
use waffle::entity::EntityRef;
use super::compact::{compact, Calls};
use super::simplify::simplify;
use waffle::{Func, FuncDecl, FunctionBody, Module, Operator, Value, ValueDef};

/// An immediate to patch: the bytes `start..end`, for the constant or call
/// `value` of the IR.
pub(super) struct Site {
    pub(super) start: usize,
    pub(super) end: usize,
    pub(super) value: Value,
}

/// An encoded body, with its patchable immediates in order.
pub struct EncodedBody {
    bytes: Vec<u8>,
    sites: Vec<Site>,
    imms: HashMap<Value, Imm>,
}

#[derive(Clone, Copy)]
enum Imm {
    Const(u32),
    Call(Func),
}

/// Placeholder call targets, far above every function index.
const CALL_BASE: u32 = 0x0800_0000;

/// Encode `body`. The `patched` values are its `i32.const`s and calls whose
/// immediates can be set later. Until then they keep the ones they have.
pub fn encode(mut body: FunctionBody, patched: &[Value]) -> Result<EncodedBody, String> {
    simplify(&mut body, patched);
    let params = body.blocks[body.entry].params.len() as u32;
    let mut imms: HashMap<Value, Imm> = HashMap::default();
    let mut order: Vec<Value> = vec![];
    for &v in patched {
        let imm = match &body.values[v] {
            ValueDef::Operator(Operator::I32Const { value }, _, _) => Imm::Const(*value),
            ValueDef::Operator(Operator::Call { function_index }, _, _) => Imm::Call(*function_index),
            d => panic!("{v} is not an immediate to patch ({d:?})"),
        };
        if imms.insert(v, imm).is_none() {
            order.push(v);
        }
    }
    // The placeholders of constants are a range that the body doesn't use.
    let n = u32::try_from(order.len()).unwrap();
    let used: Vec<u32> = body
        .values
        .entries()
        .filter_map(|(v, d)| match d {
            ValueDef::Operator(Operator::I32Const { value }, _, _) if !imms.contains_key(&v) => Some(*value),
            _ => None,
        })
        .collect();
    let const_base = (0x40u32..0x80)
        .map(|hi| hi << 24)
        .find(|&b| !used.iter().any(|&u| (b..b + n).contains(&u)))
        .ok_or("no free range of constants")?;
    for (&v, i) in order.iter().zip(0u32..) {
        match &mut body.values[v] {
            ValueDef::Operator(Operator::I32Const { value }, _, _) => *value = const_base + i,
            ValueDef::Operator(Operator::Call { function_index }, _, _) => *function_index = Func::new((CALL_BASE + i) as usize),
            _ => unreachable!(),
        }
    }
    let mut calls = Calls::default();
    for def in body.values.values() {
        let ValueDef::Operator(op, args, tys) = def else { continue };
        match op {
            Operator::Call { function_index } => {
                calls.functions.insert(function_index.index() as u32, (args.len() as u32, tys.len() as u32));
            }
            Operator::CallIndirect { sig_index, .. } => {
                calls.signatures.insert(sig_index.index() as u32, (args.len() as u32, tys.len() as u32));
            }
            _ => {}
        }
    }
    let bytes = body.compile().map_err(|e| format!("encoding a body: {e}"))?.into_raw_body();
    let mut sites = vec![];
    let mut ops = BodyReader::new(BinaryReader::new(&bytes, 0)).get_operators_reader().map_err(|e| e.to_string())?;
    while !ops.eof() {
        let (op, at) = ops.read_with_offset().map_err(|e| e.to_string())?;
        let i = match op {
            Op::I32Const { value } => (value as u32).wrapping_sub(const_base),
            Op::Call { function_index } => function_index.wrapping_sub(CALL_BASE),
            _ => continue,
        };
        if i < n {
            sites.push(Site { start: at + 1, end: ops.original_position(), value: order[i as usize] });
        }
    }
    let compacted = compact(&bytes, params, &calls, &mut sites);
    Ok(EncodedBody { bytes: compacted.unwrap_or(bytes), sites, imms })
}

impl EncodedBody {
    /// The body's code with the immediates that are set now.
    fn into_code(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes.len());
        let mut at = 0;
        for s in &self.sites {
            out.extend_from_slice(&self.bytes[at..s.start]);
            match self.imms[&s.value] {
                Imm::Const(c) => sleb128(&mut out, c as i32),
                Imm::Call(f) => leb128(&mut out, u32::try_from(f.index()).unwrap()),
            }
            at = s.end;
        }
        out.extend_from_slice(&self.bytes[at..]);
        out
    }
}

pub(super) fn leb128(out: &mut Vec<u8>, mut v: u32) {
    while v >= 0x80 {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8);
}

fn sleb128(out: &mut Vec<u8>, mut v: i32) {
    while !(-0x40..0x40).contains(&v) {
        out.push(v as u8 | 0x80);
        v >>= 7;
    }
    out.push(v as u8 & 0x7f);
}

/// The encoded bodies of a module's scripts. In the module they are empty
/// until [`Encoded::finish`].
#[derive(Default)]
pub struct Encoded {
    bodies: HashMap<Func, EncodedBody>,
}

impl Encoded {
    pub fn insert(&mut self, f: Func, body: EncodedBody) {
        self.bodies.insert(f, body);
    }

    /// Set the immediate of the constant `v` in `f`.
    pub fn set_const(&mut self, f: Func, v: Value, value: u32) {
        match self.bodies.get_mut(&f).and_then(|b| b.imms.get_mut(&v)) {
            Some(Imm::Const(c)) => *c = value,
            _ => panic!("set_const: {v} in {f} is not a constant to patch"),
        }
    }

    /// Set the target of the call `v` in `f`.
    pub fn set_call(&mut self, f: Func, v: Value, target: Func) {
        match self.bodies.get_mut(&f).and_then(|b| b.imms.get_mut(&v)) {
            Some(Imm::Call(t)) => *t = target,
            _ => panic!("set_call: {v} in {f} is not a call to patch"),
        }
    }

    /// Give the module's functions their code.
    pub fn finish(self, m: &mut Module) {
        for (f, body) in self.bodies {
            match &mut m.funcs[f] {
                FuncDecl::Compiled(_, _, code) => *code = body.into_code(),
                _ => unreachable!("{f} is not an encoded function"),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use waffle::{SignatureData, Terminator, Type};

    /// Patching encoded code gives the same bytes as encoding the final IR, also
    /// where an immediate gets longer or shorter or isn't patched.
    #[test]
    fn patched_code_equals_encoded_final_ir() {
        let module = || {
            let mut m = Module::empty();
            let sig = m.signatures.push(SignatureData { params: vec![], returns: vec![Type::I32] });
            (m, sig)
        };
        let build = |consts: [u32; 4], targets: [usize; 2]| {
            let (m, sig) = module();
            let mut b = FunctionBody::new(&m, sig);
            let e = b.entry;
            let vs: Vec<Value> = consts.iter().map(|&value| b.add_op(e, Operator::I32Const { value }, &[], &[Type::I32])).collect();
            let cs: Vec<Value> = targets
                .iter()
                .map(|&t| b.add_op(e, Operator::Call { function_index: Func::new(t) }, &[], &[Type::I32]))
                .collect();
            let mut sum = vs[0];
            for &v in vs[1..].iter().chain(&cs) {
                sum = b.add_op(e, Operator::I32Add, &[sum, v], &[Type::I32]);
            }
            b.set_terminator(e, Terminator::Return { values: vec![sum] });
            (b, vs, cs)
        };
        // The third constant isn't patched. It is the first placeholder that
        // `encode` would try.
        let (b, vs, cs) = build([0, u32::MAX, 0x4000_0000, 7], [1, 2]);
        let code = encode(b, &[vs[0], vs[1], vs[3], cs[0], cs[1]]).unwrap();
        let f = Func::new(0);
        let mut encoded = Encoded::default();
        encoded.insert(f, code);
        for (v, value) in [(vs[0], 64), (vs[1], 0x8000_0000)] {
            encoded.set_const(f, v, value);
        }
        encoded.set_call(f, cs[1], Func::new(20_000));
        let (mut m, sig) = module();
        m.funcs.push(FuncDecl::Compiled(sig, "f".into(), vec![]));
        encoded.finish(&mut m);
        let (want, vs, cs) = build([64, 0x8000_0000, 0x4000_0000, 7], [1, 20_000]);
        let FuncDecl::Compiled(_, _, got) = &m.funcs[f] else { unreachable!() };
        assert_eq!(*got, encode(want, &[vs[0], vs[1], vs[3], cs[0], cs[1]]).unwrap().into_code());
    }
}
