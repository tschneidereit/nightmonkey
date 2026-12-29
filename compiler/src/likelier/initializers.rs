//! The callees of a class constructor's field initializer calls.
//!
//! The frontend makes a function of each instance field's initializer (and of
//! each private accessor's definition). Evaluating the class puts them in an
//! array in the `.initializers` binding of a scope around the constructor. The
//! constructor, or the function with the `super` call, calls each with `this`:
//!
//! ```text
//! GetAliasedVar .initializers; CheckAliasedLexical
//! Dup; Int8 i; GetElem; GetLocal this; CallIgnoresRv 0; Pop    (per field)
//! ```
//!
//! Both shapes are matched in the bytecode. Compiled code still guards the
//! callee of each call, so a wrong match can't change what it does.

use crate::bytecode::{JSOp, Script};
use super::privates::PrivateNames;
use crate::ids::{EnvSlot, NameId, Pc, ScriptId, Site};
use crate::source::{aliased_scope_at, Source, SourceObject, SourceObjectId};
use rustc_hash::FxHashMap as HashMap;

/// An environment slot: the scope that has it, and its index.
type EnvBinding = (SourceObjectId, u32);

/// The initializer calls that `collect` found.
#[derive(Default)]
pub struct Initializers {
    /// The script of each initializer call's callee.
    pub calls: HashMap<Site, ScriptId>,
    /// The `GetElem` that reads each callee.
    pub reads: Vec<Site>,
}

/// Finds the initializer calls of every class in `source`.
pub fn collect(source: &Source) -> Initializers {
    let mut arrays: HashMap<EnvBinding, Vec<ScriptId>> = HashMap::default();
    for (_, obj) in source.objects() {
        if let SourceObject::Script(script) = obj {
            collect_arrays(source, script, &mut arrays);
        }
    }
    let mut found = Initializers::default();
    if arrays.is_empty() {
        return found;
    }
    for (id, obj) in source.objects() {
        if let SourceObject::Script(script) = obj {
            collect_calls(source, script, ScriptId::new(id.id()), &arrays, &mut found);
        }
    }
    found
}

/// Calls `f` with each op of `script`, its pc and its bytes.
pub(super) fn each_op(script: &Script, mut f: impl FnMut(Pc, JSOp, &[u8])) {
    let mut parser = script.parser();
    let len = script.bytecode.len();
    loop {
        let at = len - parser.remaining();
        let Some(op) = parser.next_op() else { break };
        let size = op.len() as usize;
        f(Pc::new(u32::try_from(at).unwrap()), op, &script.bytecode[at..at + size]);
        if parser.advance(size - 1).is_none() {
            break;
        }
    }
}

/// The name of a field: an atom, or the name that stands for a private name.
#[derive(Clone, Copy)]
pub enum FieldName {
    Atom(SourceObjectId),
    Private(NameId),
}

/// The name of the field that initializer `script` defines, if it is known.
/// The field is the last property that the script defines. Earlier definitions
/// are properties of literals in the field's value. The script reads the
/// private name of the field before it computes the value.
pub fn field_name(source: &Source, privates: &PrivateNames, script: &Script) -> Option<FieldName> {
    let mut name = None;
    let mut first_key = None;
    each_op(script, |pc, op, bytes| match op {
        JSOp::GetAliasedVar if first_key.is_none() => {
            first_key = env_binding(source, script, pc, bytes).and_then(|(scope, slot)| privates.of_binding(scope, slot));
        }
        JSOp::InitProp => name = script.gcthings.get(u32_at(bytes, 1) as usize).copied().map(FieldName::Atom),
        JSOp::InitHiddenElem => name = first_key.map(FieldName::Private),
        JSOp::InitElem | JSOp::InitLockedElem => name = None,
        _ => {}
    });
    name
}

fn u16_at(bytes: &[u8], i: usize) -> u16 {
    u16::from_le_bytes([bytes[i], bytes[i + 1]])
}

pub(super) fn u32_at(bytes: &[u8], i: usize) -> u32 {
    u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]])
}

/// The scope and slot that the aliased-variable op `bytes` at `pc` names.
pub(super) fn env_binding(source: &Source, script: &Script, pc: Pc, bytes: &[u8]) -> Option<EnvBinding> {
    let slot = u32::from_le_bytes([bytes[3], bytes[4], bytes[5], 0]);
    Some((aliased_scope_at(source, script, pc, u16_at(bytes, 1))?, slot))
}

/// The arrays of closures that `script` makes for `.initializers` bindings.
fn collect_arrays(source: &Source, script: &Script, out: &mut HashMap<EnvBinding, Vec<ScriptId>>) {
    let mut array: Vec<Option<ScriptId>> = vec![];
    let mut closure = None;
    each_op(script, |pc, op, bytes| match op {
        JSOp::NewArray => {
            array = vec![None; (u32_at(bytes, 1) as usize).min(256)];
            closure = None;
        }
        JSOp::Lambda => closure = script.gcthings.get(u32_at(bytes, 1) as usize).and_then(|&g| lambda_script(source, g)),
        JSOp::InitElemArray => {
            if let Some(e) = array.get_mut(u32_at(bytes, 1) as usize) {
                *e = closure.take();
            }
        }
        JSOp::InitAliasedLexical => {
            let all: Option<Vec<ScriptId>> = array.iter().copied().collect();
            if let Some(fns) = all.filter(|fns| !fns.is_empty()) {
                if let Some(b) = env_binding(source, script, pc, bytes).filter(|&b| is_initializers(source, b)) {
                    out.insert(b, fns);
                }
                array.clear();
            }
        }
        _ => {}
    });
}

/// The calls that `script` makes of the elements of `arrays`.
fn collect_calls(
    source: &Source,
    script: &Script,
    sid: ScriptId,
    arrays: &HashMap<EnvBinding, Vec<ScriptId>>,
    out: &mut Initializers,
) {
    let mut array: Option<&Vec<ScriptId>> = None;
    let mut index = None;
    // The callee, and the site that read it.
    let mut callee = None;
    each_op(script, |pc, op, bytes| match op {
        JSOp::GetAliasedVar => {
            if let Some(a) = env_binding(source, script, pc, bytes).and_then(|b| arrays.get(&b)) {
                array = Some(a);
                callee = None;
            }
        }
        JSOp::Zero => index = Some(0),
        JSOp::One => index = Some(1),
        JSOp::Int8 => index = Some(usize::from(bytes[1])),
        JSOp::Uint16 => index = Some(usize::from(u16_at(bytes, 1))),
        JSOp::GetElem => {
            let fun = array.zip(index.take()).and_then(|(a, i)| a.get(i).copied());
            callee = fun.map(|k| (k, Site::new(sid, pc)));
        }
        JSOp::CallIgnoresRv => {
            if let Some((k, read)) = callee.take() {
                out.calls.insert(Site::new(sid, pc), k);
                out.reads.push(read);
            }
        }
        JSOp::CheckAliasedLexical | JSOp::Dup | JSOp::GetLocal | JSOp::CheckThis | JSOp::Pop => {}
        _ => {
            array = None;
            callee = None;
        }
    });
}

/// The script of the closure that a `Lambda` of gcthing `g` makes.
fn lambda_script(source: &Source, g: SourceObjectId) -> Option<ScriptId> {
    if g.is_other() {
        return None;
    }
    match source.object(g) {
        SourceObject::Object(o) => o.script.map(|k| ScriptId::new(k.id())),
        SourceObject::Script(_) => Some(ScriptId::new(g.id())),
        _ => None,
    }
}

fn is_initializers(source: &Source, (scope, slot): EnvBinding) -> bool {
    has_binding(source, scope, slot, |name| name.iter().copied().eq(".initializers".encode_utf16()))
}

/// Whether environment slot `slot` of `scope` holds a private name.
pub fn is_private_name(source: &Source, scope: SourceObjectId, slot: EnvSlot) -> bool {
    has_binding(source, scope, slot.get(), |name| name.first() == Some(&u16::from(b'#')))
}

/// Whether `scope` has a binding in environment slot `slot` whose name `is`
/// accepts.
fn has_binding(source: &Source, scope: SourceObjectId, slot: u32, is: impl Fn(&[u16]) -> bool) -> bool {
    let SourceObject::Scope(s) = source.object(scope) else {
        return false;
    };
    s.bindings.iter().any(|&(name, _, env)| {
        env == Some(slot) && !name.is_other() && matches!(source.object(name), SourceObject::String(n) if is(n.chars()))
    })
}
