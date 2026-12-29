//! What `super` names in the classes and object literals of the snapshot.
//!
//! `super(...)` calls the prototype of the running constructor, and `super.f`
//! reads from the prototype of the object that the running method was defined on
//! (its home object). Both are found in the heap that the snapshot has. They are
//! predictions: compiled code reads the prototypes and guards what it calls.

use super::types::Agreed;
use crate::bytecode::{JSOp, Script};
use crate::constants::CHAIN_DEPTH;
use crate::ids::ScriptId;
use crate::source::{ObjectKind, Source, SourceObject, SourceObjectId};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

#[derive(Default)]
pub struct Supers {
    /// The script of each derived constructor's prototype.
    pub parents: HashMap<ScriptId, ScriptId>,
    /// The prototype of the home object of each script that uses `super.f`.
    pub bases: HashMap<ScriptId, SourceObjectId>,
    /// The derived constructors whose outermost parent is a native function such as
    /// `Array`. That function allocates their objects, without a layout.
    pub native: HashSet<ScriptId>,
}

fn uses(script: &Script, op: JSOp) -> bool {
    script.parser().opcodes().any(|o| o == op)
}

fn agreed<V: Copy + PartialEq>(m: &HashMap<ScriptId, Agreed<V>>) -> HashMap<ScriptId, V> {
    m.iter().filter_map(|(&k, a)| Some((k, a.value()?))).collect()
}

/// Whether the outermost parent of the derived constructor `f` is a native function.
fn extends_native(source: &Source, f: SourceObjectId) -> Option<bool> {
    let mut at = f;
    for _ in 0..CHAIN_DEPTH {
        if at.is_other() {
            return None;
        }
        let SourceObject::Object(o) = source.object(at) else { return None };
        let Some(s) = o.script else { return (o.kind == ObjectKind::Function).then_some(true) };
        match source.object(s) {
            SourceObject::Script(s) if s.is_derived_class_ctor() => at = o.proto?,
            _ => return Some(false),
        }
    }
    None
}

/// Finds the parents and the home objects' prototypes in `source`. A script
/// whose functions disagree has neither.
pub fn collect(source: &Source) -> Supers {
    let mut derived = HashMap::default();
    let mut native = HashMap::<ScriptId, Agreed<bool>>::default();
    let mut methods = HashMap::default();
    for (id, obj) in source.objects() {
        if let SourceObject::Script(script) = obj {
            let k = ScriptId::new(id.id());
            if script.is_derived_class_ctor() {
                derived.insert(k, Agreed::default());
            }
            if uses(script, JSOp::SuperBase) {
                methods.insert(k, Agreed::default());
            }
        }
    }
    for (id, obj) in source.objects() {
        let SourceObject::Object(o) = obj else { continue };
        let ctor = o.script.map(|s| ScriptId::new(s.id()));
        if let Some((k, a)) = ctor.and_then(|k| Some((k, derived.get_mut(&k)?))) {
            if let Some(n) = extends_native(source, id) {
                native.entry(k).or_default().observe(n);
            }
            // The function that a script clones to make closures has no prototype.
            if let Some(p) = o.proto.and_then(|p| source.fn_script(p)) {
                a.observe(p);
            }
        }
        // A class's constructor is the `constructor` property of its prototype,
        // which is its home object.
        let Some(p) = o.proto else { continue };
        for &(_, v) in &o.properties {
            if let Some(a) = source.fn_script(v).and_then(|k| methods.get_mut(&k)) {
                a.observe(p);
            }
        }
    }
    Supers {
        parents: agreed(&derived),
        bases: agreed(&methods),
        native: agreed(&native).into_iter().filter_map(|(k, n)| n.then_some(k)).collect(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source::ObjectData;

    /// The classes that extend a native function, directly or through another class,
    /// are `native`. A class with a scripted base class isn't.
    #[test]
    fn classes_with_a_native_base() {
        let class = |derived: bool| {
            let mut bytecode = vec![JSOp::RetRval as u8];
            if derived {
                bytecode.insert(0, JSOp::CheckReturn as u8);
            }
            SourceObject::Script(Script {
                bytecode,
                addr: 0,
                gcthings: Vec::new(),
                resume_offsets: Vec::new(),
                try_notes: Vec::new(),
                scope_notes: Vec::new(),
                body_scope: None,
                nargs: 0,
                is_generator_or_async: false,
                is_class_ctor: true,
                strict: true,
                has_mapped_args: false,
                pos: None,
            })
        };
        let function = |script: Option<u32>, proto: Option<u32>| {
            SourceObject::Object(ObjectData {
                non_native: false,
                kind: ObjectKind::Function,
                slots_exact: false,
                exact_prefix: 0,
                script: script.map(SourceObjectId::new),
                name: None,
                proto: proto.map(SourceObjectId::new),
                builtin_id: None,
                properties: Vec::new(),
                elements: Vec::new(),
                accessors: Vec::new(),
            })
        };
        let source = Source {
            objects: vec![
                class(false),
                class(true),
                class(true),
                class(true),
                function(None, None),
                function(Some(0), None),
                function(Some(1), Some(4)),
                function(Some(2), Some(6)),
                function(Some(3), Some(5)),
                // The functions that the scripts clone.
                function(Some(1), None),
                function(Some(3), None),
            ],
            global_object: None,
            selfhosted: Vec::new(),
            host: None,
            regex_programs: Vec::new(),
        };
        let mut native: Vec<ScriptId> = collect(&source).native.into_iter().collect();
        native.sort_unstable();
        assert_eq!(native, [ScriptId::new(1), ScriptId::new(2)]);
    }
}
