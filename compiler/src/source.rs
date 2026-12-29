//! Abstractions around the input to the AOT translator (the "source").
//!
//! The source is an object graph, with various kinds of objects (what
//! SpiderMonkey calls "GC things"):
//!
//! - native JS objects (including functions and plain objects with
//!   properties/elements)
//! - JS strings/atoms
//! - Bytecode hanging off of JS function objects
//!
//! Starting from one function with bytecode (the script toplevel), the
//! translator compiles the scripts reachable from it, together with a
//! snapshot of the heap they build.
//!
//! This source is read out of the engine's linear memory (`night-snapshot`)
//! before translation runs. The `Source` struct below is the sole input; we
//! do not accept any other information via side-paths.

use crate::bytecode;
use crate::ids::JsString;
use crate::ids::ScriptId;

pub mod dump;

/// Program source (including object graph and nested scripts) for
/// analysis.
#[derive(Debug)]
pub struct Source {
    pub objects: Vec<SourceObject>,
    /// The live global object (post-setup snapshot ingestion), if this
    /// source was built by the live-heap walk. Its own properties seed
    /// the `Global(name)` bindings (global-from-live).
    pub global_object: Option<SourceObjectId>,
    /// Self-hosted function scripts included beyond the user program tree:
    /// `(script id, dotted global path, e.g. "Array.prototype.forEach")`.
    /// They get no tree ordinal; the merge emits name-keyed patch entries
    /// the reactor resolves and arms at startup.
    pub selfhosted: Vec<(SourceObjectId, String)>,
    /// Regexps for AOT compilation to Wasm matchers, deduped by (pattern,
    /// flags).
    pub regex_programs: Vec<RegexProgramSrc>,
    pub host: Option<HostAddrs>,
}

/// Addresses in the engine that are the same in every run of the captured
/// module: of static data, and of parts of the runtime that never move. 0 if not
/// known.
#[derive(Clone, Copy, Debug)]
pub struct HostAddrs {
    pub function_class: u32,
    pub extended_function_class: u32,
    pub plain_class: u32,
    pub array_class: u32,
    pub nursery_position: u32,
    pub nursery_end: u32,
    pub static_strings: u32,
    pub interrupt_bits: u32,
    pub emulates_undefined_fuse: u32,
    pub zone: u32,
}

/// One regexp's irregexp compilation artifacts (both subject encodings), as
/// extracted by the driver at AOT-compile time.
#[derive(Debug)]
pub struct RegexProgramSrc {
    pub pattern: JsString,
    pub flags: u32,
    /// The string that the regexp matches, if it only matches that string. It
    /// then has no bytecode.
    pub atom: Vec<u16>,
    pub latin1_bytecode: Vec<u8>,
    pub twobyte_bytecode: Vec<u8>,
    /// RegExpShared::getMaxRegisters().
    pub num_registers: u32,
    /// pairCount (whole match + captures); output regs = 2 * pair_count.
    pub pair_count: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceObjectId(u32);
impl SourceObjectId {
    pub const fn new(id: u32) -> SourceObjectId {
        SourceObjectId(id)
    }
    pub fn id(&self) -> u32 {
        self.0
    }
    pub fn is_other(&self) -> bool {
        *self == Self::other()
    }
    pub const fn other() -> Self {
        Self(u32::MAX)
    }
}

impl Source {
    pub fn object(&self, id: SourceObjectId) -> &SourceObject {
        &self.objects[usize::try_from(id.id()).unwrap()]
    }

    /// The script behind a scripted function object: `None` for a native
    /// (which has no script), a non-function, or an untranscribed
    /// reference.
    pub fn fn_script(&self, id: SourceObjectId) -> Option<ScriptId> {
        if id.is_other() {
            return None;
        }
        let SourceObject::Object(ObjectData {
            kind: ObjectKind::Function,
            script: Some(s),
            ..
        }) = self.object(id)
        else {
            return None;
        };
        Some(ScriptId::new(s.id()))
    }

    pub fn object_mut(&mut self, id: SourceObjectId) -> &mut SourceObject {
        &mut self.objects[usize::try_from(id.id()).unwrap()]
    }

    pub fn push(&mut self, obj: SourceObject) -> SourceObjectId {
        let id = u32::try_from(self.objects.len()).unwrap();
        let id = SourceObjectId(id);
        self.objects.push(obj);
        id
    }

    pub fn objects(&self) -> impl Iterator<Item = (SourceObjectId, &'_ SourceObject)> + '_ {
        self.objects
            .iter()
            .enumerate()
            .map(|(i, obj)| (SourceObjectId::new(u32::try_from(i).unwrap()), obj))
    }
}

#[derive(Debug)]
pub enum SourceObject {
    Object(ObjectData),
    Script(bytecode::Script),
    String(JsString),
    Primitive(Primitive),
    Scope(ScopeData),
    /// A symbol value and its address. There is one node per distinct symbol (the
    /// walker dedups by address), so the id is its identity.
    Symbol(u32),
}

/// A native JS object gcthing: a plain object, an array, or a function.
#[derive(Debug)]
pub struct ObjectData {
    pub non_native: bool,
    pub kind: ObjectKind,
    /// Heap-oracle certification (kind bit 8 on the wire): the object's
    /// own properties are exactly data properties (with keys as in `properties`) at slots 0..n-1,
    /// all fixed, non-dictionary -- the precondition for stamping the
    /// image object with a SLOTS-carrying layout word.
    pub slots_exact: bool,
    /// The number of leading `properties` that this is true for.
    pub exact_prefix: u32,
    pub script: Option<SourceObjectId>,
    /// For functions: the function's explicit name, used by declaration
    /// instantiation.
    pub name: Option<SourceObjectId>,
    /// The object's concrete `[[Prototype]]`, recorded from the live heap
    /// (post-setup snapshot ingestion). `None` for the static gcthing walk,
    /// where the proto is synthesized from `kind`. Only set for
    /// non-primordial protos; a primordial (or null) proto is left `None` so
    /// transcription falls back to the `kind`-based builtin proto.
    pub proto: Option<SourceObjectId>,
    /// If this live object is a recognized primordial (its raw `BuiltinId` as
    /// u8): the identity overlay -- transcription reuses the described builtin
    /// abstraction (with its effect / pinned summary) instead of allocating a
    /// fresh one, and does not transcribe its fields (the description provides
    /// them).
    pub builtin_id: Option<u8>,
    /// The key and value of each own data property. A key is a string, or the
    /// symbol of a private name.
    pub properties: Vec<(SourceObjectId, SourceObjectId)>,
    pub elements: Vec<(u32, SourceObjectId)>,
    /// The name, getter and setter of each own accessor property with a string
    /// key.
    pub accessors: Vec<(SourceObjectId, Option<SourceObjectId>, Option<SourceObjectId>)>,
}

/// A static scope (js::Scope). Scopes form a static chain via `enclosing`
/// that crosses script boundaries; a scope with `has_environment` creates a
/// runtime environment object (CallObject, lexical env, ...) on every entry,
/// holding its aliased bindings.
#[derive(Debug)]
pub struct ScopeData {
    /// Raw js::ScopeKind, for debugging.
    pub kind: u8,
    pub has_environment: bool,
    pub enclosing: Option<SourceObjectId>,
    /// (name, is_var, environment slot if the binding is closed-over) for each
    /// binding declared in the scope; used by declaration-instantiation and
    /// named-lambda modeling.
    pub bindings: Vec<(SourceObjectId, bool, Option<u32>)>,
    /// (env slot, value) pairs read from a live environment object
    /// (CallObject) captured by the post-setup snapshot. Seeds the scope's
    /// environment abstraction with the concrete values a setup-created
    /// closure holds, so steady-state `GetAliasedVar` resolves to them.
    pub env_slot_values: Vec<(u32, SourceObjectId)>,
    /// Whether the snapshot has an environment object of this scope. If it has
    /// several, `env_slot_values` lacks the slots in which they differ.
    pub has_live_env: bool,
    /// Whether this is a (Strict)NamedLambda scope: the scope holding a named
    /// function expression's self-name binding, which the VM initializes to
    /// the closure at creation.
    pub is_named_lambda: bool,
    /// `numFixedSlots` of the scope's environment shape (the template every
    /// environment object of this scope is created from), when the snapshot
    /// carried one. Lets an aliased-var access address its slot statically
    /// instead of decoding the fixed/dynamic split from the live shape.
    pub env_nfixed: Option<u32>,
}

/// The static scope an aliased-var access at `pc` in `script` names:
/// the innermost scope note covering `pc` (else the body scope), then
/// `hops` environment-creating scopes outward. Shared by the analysis and
/// the emitter so both address the same environment object.
pub fn aliased_scope_at(
    source: &Source,
    script: &bytecode::Script,
    pc: crate::ids::Pc,
    hops: u16,
) -> Option<SourceObjectId> {
    let mut cur = match script.scope_note_at(pc) {
        Some(n) if n.gcthing_index != u32::MAX => {
            script.gcthings.get(n.gcthing_index as usize).copied().filter(|gc| !gc.is_other())
        }
        _ => script.body_scope,
    }?;
    let mut remaining = i32::from(hops);
    loop {
        let SourceObject::Scope(ScopeData {
            has_environment,
            enclosing,
            ..
        }) = source.object(cur)
        else {
            return None;
        };
        if *has_environment {
            if remaining == 0 {
                return Some(cur);
            }
            remaining -= 1;
        }
        cur = (*enclosing)?;
    }
}

/// The scope and environment slot that hold `script`'s own `this` for the
/// closures that use it. The prologue sets the slot, and nothing else does.
/// `None` for the constructor of a derived class, which sets it when `super`
/// returns.
pub fn this_binding(source: &Source, script: &bytecode::Script) -> Option<(SourceObjectId, u32)> {
    let scope = script.body_scope?;
    let SourceObject::Scope(s) = source.object(scope) else {
        return None;
    };
    let is_this = |name: SourceObjectId| {
        !name.is_other()
            && matches!(source.object(name), SourceObject::String(n)
                if n.chars().iter().copied().eq(".this".encode_utf16()))
    };
    let slot = s.bindings.iter().find(|b| b.2.is_some() && is_this(b.0))?.2?;
    (!script.is_derived_class_ctor()).then_some((scope, slot))
}

impl SourceObject {
    /// Unwrap as an `Object`, panicking otherwise.
    pub fn as_object_mut(&mut self) -> &mut ObjectData {
        let SourceObject::Object(obj) = self else {
            panic!("not an object");
        };
        obj
    }

    /// Unwrap as a `Scope`, panicking otherwise.
    pub fn as_scope_mut(&mut self) -> &mut ScopeData {
        let SourceObject::Scope(scope) = self else {
            panic!("not a scope");
        };
        scope
    }

    /// Unwrap as a `Script`, panicking otherwise.
    pub fn as_script_mut(&mut self) -> &mut bytecode::Script {
        let SourceObject::Script(script) = self else {
            panic!("not a script");
        };
        script
    }
}

/// The class of an object gcthing, as far as the analysis needs to
/// distinguish: it determines the object's `[[Prototype]]` and exotic
/// behaviors.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObjectKind {
    /// Any class we don't model (Date, RegExp, Proxy, ...):
    /// conservatively unknown contents and proto.
    Other,
    Plain,
    Array,
    Function,
    /// A fixed-length typed-array view, with its element kind's 1-based
    /// code (the `opsem::TaKind` order). Transcribed by the oracle for
    /// receiver homing; no properties or elements ride it.
    TypedArray(u8),
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Primitive {
    Undefined,
    Null,
    Boolean(bool),
    Int32(i32),
    Double(f64),
}
