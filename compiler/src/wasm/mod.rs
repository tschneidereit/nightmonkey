//! AOT Wasm codegen: the emitter submodule.
//!
//! `layout_env` runs the analysis prepass and computes the reserved
//! linear-memory region layout; `translate_all` compiles every compilable
//! script (and regex program) into a Wasm function body (see `translate`);
//! the rest run interpreted. Consumed by the in-process batch builder
//! (`inprocess`, driven by `wasm-jit-runner`) and by the external snapshot
//! compiler (`nightmonkey`).

use crate::facts::{Claim, LikelyFacts};
use crate::ids::{JsString, LayoutKey, NameId, Names, Pc, ScriptId, Site, StampKey};
use std::collections::BTreeMap;

use baseline::layout::{ResumeNumbers, ResumeWord};
use waffle::{ExportKind, Func, FuncDecl, Module, Operator, SignatureData, Table, Type, ValueDef};

use crate::options::Options;
use crate::region_shape as shape;
use crate::source::{ObjectData, ObjectKind, Source, SourceObject, SourceObjectId};
use rayon::prelude::*;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

pub mod baseline;
mod coalesce;
mod compact;
pub mod encode;
pub mod mir;
pub mod tier;
pub use mir::abi::EARLY_KEY_MAX;

/// The image-patch constants for snapshot-object stamping (nightmonkey's
/// main patches the class word straight into the snapshot bytes): the
/// likely-class word's byte offset in a JSObject, and the SLOTS validity
/// bit. Values mirror `mir::abi` (OBJ_CLASS_IDX_OFFSET, CLASS_WORD_SLOTS).
pub mod stamp {
    pub const WORD_OFFSET: u32 = 4;
    pub const SLOTS: u32 = 0x0002_0000;
    /// The TYPES (SHALLOW) validity bit.
    pub const TYPES: u32 = super::mir::abi::CLASS_WORD_SHALLOW;
    /// The CLOSED bit (no own property outside the row).
    pub const CLOSED: u32 = super::mir::abi::CLASS_WORD_CLOSED;
    /// The bit of an object with a property outside its row.
    pub const ADV_INELIGIBLE: u32 = super::mir::abi::CLASS_WORD_ADV_INELIGIBLE;
    pub const SHAPE_OFFSET: u32 = super::mir::abi::SHAPE_OFFSET;
    pub const SHAPE_IMMUTABLE_FLAGS_OFFSET: u32 = super::mir::abi::SHAPE_IMMUTABLE_FLAGS_OFFSET;
    pub const SHAPE_FIXED_SLOTS_SHIFT: u32 = super::mir::abi::SHAPE_FIXED_SLOTS_SHIFT;
    pub const SHAPE_FIXED_SLOTS_MASK_BITS: u32 = super::mir::abi::SHAPE_FIXED_SLOTS_MASK_BITS;
    pub const FIXED_SLOTS_BASE: u32 = super::mir::abi::FIXED_SLOTS_BASE;
    /// The high words of values.
    pub const TAG_STRING: u32 = super::translate::TAG_STRING as u32;
    pub const TAG_BIGINT: u32 = super::translate::TAG_BIGINT_HI;
    pub const TAG_OBJECT: u32 = super::translate::TAG_OBJECT as u32;
}
pub use mir::helpers::{
    build_call_classify_helper, build_elem_append_helper, build_elem_mega_helpers,
    build_ic_set_cold_helper,
};
pub mod inprocess;
mod reducible;
mod simplify;
pub mod regex;
pub mod translate;
pub mod viz;

pub fn find_export_func(m: &Module, name: &str) -> Result<Func, String> {
    m.exports
        .iter()
        .find_map(|e| match &e.kind {
            ExportKind::Func(f) if e.name == name => Some(*f),
            _ => None,
        })
        .ok_or_else(|| format!("runtime export `{name}` not found"))
}

/// The shared C-function-pointer table (`__indirect_function_table`). Prefer
/// the export of that name; fall back to the single defined table.
pub fn find_indirect_table(m: &Module) -> Result<Table, String> {
    for e in &m.exports {
        if let ExportKind::Table(t) = &e.kind {
            if e.name == "__indirect_function_table" {
                return Ok(*t);
            }
        }
    }
    m.tables
        .iter()
        .next()
        .ok_or_else(|| "runtime module has no table".to_string())
}

/// Place `func` in `__indirect_function_table` at the next free index and
/// return that index (the C-function-pointer value). The backend emits one
/// active elem segment per entry at its index; bump `initial` to cover it.
pub fn place_in_table(m: &mut Module, func: Func) -> Result<u32, String> {
    let table = find_indirect_table(m)?;
    let elems = m.tables[table]
        .func_elements
        .as_mut()
        .ok_or_else(|| "indirect table has no func_elements".to_string())?;
    let index = elems.len() as u32;
    elems.push(func);
    if (m.tables[table].initial as u32) < index + 1 {
        m.tables[table].initial = u64::from(index + 1);
    }
    Ok(index)
}

/// Returns an upper bound of `body`'s size in Wasm, where it contains `patches`
/// placeholders. Serializing a large body is slow, so the result is only an
/// estimate if the number of values shows that the body is far below or above
/// `max` bytes. `body` must be reducible, since waffle could take exponential
/// time and memory otherwise.
fn wasm_size_bound(body: &waffle::FunctionBody, patches: usize, max: usize) -> Result<usize, String> {
    /// A value takes 4 to 5 bytes on average.
    const MIN_VALUE_BYTES: usize = 3;
    const MAX_VALUE_BYTES: usize = 15;
    /// Patching can lengthen a placeholder's LEB128 immediate from 1 byte to 5.
    const MAX_PATCH_GROWTH: usize = 4;
    let values = body.values.len();
    if values * MAX_VALUE_BYTES < max {
        return Ok(values * MAX_VALUE_BYTES);
    }
    if values * MIN_VALUE_BYTES > max {
        return Ok(values * MIN_VALUE_BYTES);
    }
    let func = body.compile().map_err(|e| format!("measuring a body: {e}"))?;
    Ok(func.byte_len() + patches * MAX_PATCH_GROWTH)
}

/// A `night_abi_sig` adapter for a widened-ABI body: forwards the params,
/// calls the body, drops the `eff` result, returns `err`. This is what
/// sits in the C-visible funcref table (and behind `nightFuncIndex`), so
/// the runtime's `NightFn` pointer type and every `call_indirect` keep the
/// single-result signature; only patched direct calls see multivalue.
fn abi_adapter(m: &mut Module, sig1: waffle::Signature, body_fn: Func, sid: u32) -> Func {
    let mut b = waffle::FunctionBody::new(m, sig1);
    let entry = b.entry;
    let params: Vec<waffle::Value> = b.blocks[entry].params.iter().map(|&(_, v)| v).collect();
    let arg_list = b.arg_pool.from_iter(params.into_iter());
    let tys = b.type_pool.from_iter([Type::I32, Type::I32].into_iter());
    let call = b.add_value(ValueDef::Operator(
        Operator::Call {
            function_index: body_fn,
        },
        arg_list,
        tys,
    ));
    b.append_to_block(entry, call);
    let err = b.add_value(ValueDef::PickOutput(call, 0, Type::I32));
    b.append_to_block(entry, err);
    b.set_terminator(entry, waffle::Terminator::Return { values: vec![err] });
    m.funcs
        .push(FuncDecl::Body(sig1, format!("night_adapter_{sid}"), b))
}

/// Patch each `(func, value, row)` site's reserved `I32Const` placeholder to
/// `base + stride * row`. Shared by the cell-region and string-literal patch
/// passes, which differ only in `base` and `stride`.
pub fn patch_const(encoded: &mut encode::Encoded, patches: Vec<(Func, waffle::Value, u32)>, base: u32, stride: u32) {
    for (f, addr, row) in patches {
        encoded.set_const(f, addr, base + stride * row);
    }
}

/// The `night_runtime_regexp_builtin` kind of a self-hosted String.prototype
/// method that takes a regexp. Its bodies try that helper first.
pub(crate) fn regexp_builtin_kind(source: &crate::source::Source, sid: ScriptId) -> Option<u32> {
    use crate::region_shape::{REGEXP_BUILTIN_MATCH, REGEXP_BUILTIN_REPLACE, REGEXP_BUILTIN_SPLIT};
    let (_, name) = source.selfhosted.iter().find(|(id, _)| id.id() == sid.get())?;
    match name.as_str() {
        "String.prototype.replace" => Some(REGEXP_BUILTIN_REPLACE),
        "String.prototype.match" => Some(REGEXP_BUILTIN_MATCH),
        "String.prototype.split" => Some(REGEXP_BUILTIN_SPLIT),
        _ => None,
    }
}

/// Serialize the regex matcher descriptor table: `u32 count`, then per entry
/// `u32 flags, u32 latin1_tableidx, u32 twobyte_tableidx (0 = no matcher),
/// u32 num_registers, u32 pair_count, u32 pattern_len, pattern_len x u16`.
/// Parsed by `night_runtime_install_env`; matched against live `RegExpShared`s by
/// (pattern chars, flags). Little-endian throughout.
pub fn serialize_regex_table(entries: &[(JsString, u32, u32, u32, u32, u32)]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for (pattern, flags, l1, tb, nregs, pairs) in entries {
        out.extend_from_slice(&flags.to_le_bytes());
        out.extend_from_slice(&l1.to_le_bytes());
        out.extend_from_slice(&tb.to_le_bytes());
        out.extend_from_slice(&nregs.to_le_bytes());
        out.extend_from_slice(&pairs.to_le_bytes());
        out.extend_from_slice(&(pattern.len() as u32).to_le_bytes());
        for &u in pattern.chars() {
            out.extend_from_slice(&u.to_le_bytes());
        }
    }
    out
}

/// Likely this-layout table: `u32 flags`, `u32 count`, then per layout (in
/// layout_id order) `u32 nfields` + nfields x `u32 atomId` (field index
/// order == predicted slot) + `u32` add-check bound + nfields x `u32`
/// field claim (`Claim` bits). Interned before the
/// atom table serializes (the ids must be in it).
///
/// The compiled code does not read this table -- it bakes each site's slot
/// as an immediate, exactly as the review expects. The table exists for the
/// *other* side of the stamp: the engine's property-add chokepoint
/// (`js::night::NightAddPropCheck`, called whenever an interpreted body or
/// a generic helper adds a property to an object) has to decide what an add
/// does to the receiver's SLOTS stamp bit, and it only has the receiver's
/// class-idx word to go on. The table is how that word becomes a field
/// list.
///
/// Unconditionally clearing the bit there would be sound and much simpler,
/// and it is the wrong trade: the adds that build an object are exactly the
/// ones that would clear it. A two-phase constructor's init delegate adds
/// the tail of the row after the prefix stamp lands, and every one of those
/// adds is a name the layout predicts at the slot it is landing in. With
/// the table the hook keeps the bit through them (and through a clump
/// extension adding past a prefix); without it the stamp would be dead by
/// the time the object escaped its constructor. The per-layout add-check
/// bound serialized alongside is the same idea one step cheaper -- an add
/// past the clump's longest prefix cannot be inside any guarded prefix, so
/// the hook returns before the name search.
pub fn serialize_layout_table(env: &EnvLayout, atoms: &mut translate::AtomTable) -> Vec<u8> {
    let mut out = Vec::new();
    let flags: u32 = env.layout_mode;
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&(env.layout_ctors.len() as u32).to_le_bytes());
    for &ctor in &env.layout_ctors {
        let fields = &env.likely_class_layouts[&ctor];
        out.extend_from_slice(&(fields.len() as u32).to_le_bytes());
        for &name in fields {
            out.extend_from_slice(&atoms.intern(name).to_le_bytes());
        }
        // The add-check bound (see StampCtorIn::ext_bound): the runtime
        // fills the static bound table (the retired guard cells' region)
        // from this at install.
        let max_len = env
            .layout_ctors
            .iter()
            .filter(|&&e| {
                let ef = &env.likely_class_layouts[&e];
                ef.len() >= fields.len() && ef[..fields.len()] == fields[..]
            })
            .map(|&e| env.likely_class_layouts[&e].len())
            .max()
            .unwrap_or(fields.len());
        let bound = translate::FIXED_SLOTS_BASE + 8 * u32::try_from(max_len).unwrap();
        out.extend_from_slice(&bound.to_le_bytes());
        // Each field's predicted type (`Claim` bits, 0 = none): what the
        // set helpers check a store against to keep TYPES (§4.6), as a
        // compiled store to a known field does.
        let claims = env.layout_field_types_tx.get(&ctor.stamp());
        for name in fields {
            let c = claims.and_then(|m| m.get(name)).map_or(0, |c| u32::from(c.bits()));
            out.extend_from_slice(&c.to_le_bytes());
        }
    }
    out
}

/// `serialize_layout_table`'s flags bit: TYPES has the any-type meaning.
pub const LAYOUT_ANY_TYPES: u32 = 0x100;

/// Gname fuse table: u32 count, then per fused binding u32 atomId + u64
/// predicted literal bits (fuse cell index == position).
pub fn serialize_fuse_table(env: &EnvLayout, atoms: &mut translate::AtomTable) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(env.fused_list.len() as u32).to_le_bytes());
    for &(name, bits) in &env.fused_list {
        out.extend_from_slice(&atoms.intern(name).to_le_bytes());
        out.extend_from_slice(&bits.to_le_bytes());
    }
    out
}

/// Marks the length of a Latin-1 name in the atom table (`BuildAtoms`).
const ATOM_LATIN1: u32 = 1 << 31;

/// Serialize the property-name atom table: `u32 count`, then `count` ×
/// (`u32`, characters). The word is the number of characters, with the high bit
/// set if they are Latin-1 bytes and not UTF-16 code units. `atomId` is the
/// index. `night_runtime_install_env` interns each to a `JSAtom*`; the generic
/// property helpers index by `atomId`. Little-endian throughout.
///
/// Then the private names among them, with those of one class scope in a row:
/// `u32 count`, then `count` × (`u32 atomId`, `u32` atomId of the scope's first
/// name, `u32` environment slot, `u32` address of the symbol or 0, `u32` address
/// of the cell).
pub fn serialize_atom_table(env: &EnvLayout, atoms: &mut translate::AtomTable) -> Vec<u8> {
    let mut out = Vec::new();
    let mut privates: Vec<_> = env.facts.private_names.iter().collect();
    privates.sort_by_key(|(_, p)| p.index);
    let mut tail = vec![u32::try_from(privates.len()).unwrap()];
    for (name, p) in privates {
        let cell = env.private_cells_base + 8 * p.index;
        tail.extend([atoms.intern(name), atoms.intern(p.leader), p.slot, p.symbol.unwrap_or(0), cell]);
    }
    out.extend_from_slice(&(atoms.emitted_len() as u32).to_le_bytes());
    for name in atoms.emitted_names() {
        let len = name.len() as u32;
        if name.chars().iter().all(|&u| u <= 0xFF) {
            out.extend_from_slice(&(len | ATOM_LATIN1).to_le_bytes());
            out.extend(name.chars().iter().map(|&u| u as u8));
        } else {
            out.extend_from_slice(&len.to_le_bytes());
            out.extend(name.chars().iter().flat_map(|u| u.to_le_bytes()));
        }
    }
    for w in tail {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Serialize the global-binding name table: `u32 count`, then `count` ×
/// (`u32 char_len`, `char_len` × `u16` UTF-16 code units), in `binding_id`
/// order. The reactor pre-interns each to a `PropertyKey` at startup (mirroring
/// `gAtomIds`) so the lazy `night_runtime_resolve_global_slot` `lookupPure` never
/// re-atomizes. Little-endian throughout.
// Per binding: the UTF-16 name, then a u32 predicted-script word (the
// address of the script whose function the analysis predicts the binding
// holds, `EnvLayout::binding_preds`; 0 = no prediction). The runtime arms
// the binding's value fuse to its predicted state (3) only while the
// binding holds a compiled function of that script.
pub fn serialize_global_binding_table(
    tbl: &Names,
    names: &[NameId],
    preds: &HashMap<u32, (ScriptId, u32)>,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(&(names.len() as u32).to_le_bytes());
    for (i, &nid) in names.iter().enumerate() {
        let name = tbl.get(nid);
        out.extend_from_slice(&(name.len() as u32).to_le_bytes());
        for &u in name.chars() {
            out.extend_from_slice(&u.to_le_bytes());
        }
        let pred = preds.get(&u32::try_from(i).unwrap()).map_or(0, |&(_, addr)| addr);
        out.extend_from_slice(&pred.to_le_bytes());
    }
    out
}

/// Likely-callee facts: top-level `function
/// f(){}` declarations whose global binding is never syntactically reassigned
/// anywhere in the bundle. A call site whose callee operand provably came from
/// `GetGName f` gets a guarded direct-call arm (runtime `nightFuncIndex`
/// identity compare against the declaration's table index), so a wrong likely
/// costs one compare, never correctness -- eval/Function-constructor
/// reassignment is caught by the guard.
fn collect_likely_gname_fns(
    source: &Source,
    root_id: SourceObjectId,
    names: &mut Names,
) -> HashMap<NameId, ScriptId> {
    use crate::bytecode::OpcodeVisitor;
    let SourceObject::Script(root) = source.object(root_id) else {
        return HashMap::default();
    };
    // Candidates: the root script's named function gcthings (top-level
    // declarations and named top-level lambdas). A duplicated name is
    // dropped (re-declaration: last-wins semantics are not worth modeling).
    let mut cand: HashMap<NameId, Option<ScriptId>> = HashMap::default();
    for &g in &root.gcthings {
        if g.is_other() {
            continue;
        }
        if let SourceObject::Object(ObjectData {
            kind: ObjectKind::Function,
            script: Some(sid),
            name: Some(nid),
            ..
        }) = source.object(g)
        {
            if let SourceObject::String(n) = source.object(*nid) {
                cand.entry(names.intern(n))
                    .and_modify(|e| *e = None)
                    .or_insert(Some(ScriptId::new(sid.id())));
            }
        }
    }
    // Exclusions: any syntactic global-name write in any script (compiled or
    // interpreted) drops the name -- the guard would just always miss.
    struct Scan<'a> {
        source: &'a Source,
        script: &'a crate::bytecode::Script,
        written: &'a mut Vec<NameId>,
        names: &'a mut Names,
    }
    impl Scan<'_> {
        fn name(&mut self, idx: u32) {
            if let Some(&g) = self.script.gcthings.get(idx as usize) {
                if !g.is_other() {
                    if let SourceObject::String(sname) = self.source.object(g) {
                        let id = self.names.intern(sname);
                        self.written.push(id);
                    }
                }
            }
        }
    }
    impl OpcodeVisitor for Scan<'_> {
        fn set_g_name(&mut self, i: u32) {
            self.name(i);
        }
        fn strict_set_g_name(&mut self, i: u32) {
            self.name(i);
        }
        fn set_name(&mut self, i: u32) {
            self.name(i);
        }
        fn strict_set_name(&mut self, i: u32) {
            self.name(i);
        }
    }
    let mut written: Vec<NameId> = Vec::new();
    for (_id, obj) in source.objects() {
        if let SourceObject::Script(script) = obj {
            script.parser().visit(Scan {
                source,
                script,
                written: &mut written,
                names,
            });
        }
    }
    for w in &written {
        cand.remove(w);
    }
    cand.into_iter()
        .filter_map(|(k, v)| v.map(|sid| (k, sid)))
        .collect()
}

/// GetGName fuse: global names the root script assigns a compile-time
/// constant number/boolean/null/undefined, with the predicted boxed literal.
/// A tolerant linear constant-propagation walk of the root bytecode: literals
/// and folds over already-known globals produce constants; any control op
/// clears the abstract stack; unknown values are None. A wrong prediction is
/// Sound: the runtime helper arms a binding's fuse only when the actually
/// written value equals the prediction, and blows it on any other write.
///
/// # Why this is not just "every global name we use"
///
/// There are two global-read fast arms, and that other one already is
/// exactly that. Every syntactic `GetGName` name gets a binding id
/// (`collect_syntactic_gnames`) and, with it, a 16-byte value-fuse cell in
/// `gGlobalVals`; the runtime arms the cell with whatever value it finds,
/// and `emit_get_gname_inline_guarded`'s first arm returns those bits after
/// one fuse-word test. No compile-time prediction is involved.
///
/// This table buys the step past that: because the value is known *here*,
/// the arm pushes an IR constant rather than a load, so the read folds into
/// whatever consumes it. That is what turns a `if (VERBOSE)` or a
/// `for (i = 0; i < SIZE; i++)` over a top-level constant into no code at
/// all, and it is only available to a value the compiler holds.
///
/// # Why it is a separate walk
///
/// Because the fuse-cell address of each binding is baked into `GetGName`
/// sites as an immediate, in every script -- so the table's contents, and
/// hence its size and the base of everything laid out after it, have to be
/// final before any body is translated. Collecting it while compiling the
/// root script would need the answer before the walk that produces it, and
/// the root script is not translated first in any case.
fn collect_fused_gnames(
    source: &Source,
    root_id: SourceObjectId,
    names: &mut Names,
) -> Vec<(NameId, u64)> {
    use crate::bytecode::JSOp;
    let SourceObject::Script(root) = source.object(root_id) else {
        return Vec::new();
    };
    use translate::ConstValue as K;
    // JS ToInt32 for the bitop folds, restricted to already-integral values
    // in range (benchmark constants); anything else stays unknown.
    fn as_i32(k: Option<K>) -> Option<i32> {
        match k {
            Some(K::Number(f))
                if f.fract() == 0.0 && (-2147483648.0..=2147483647.0).contains(&f) =>
            {
                Some(f as i32)
            }
            _ => None,
        }
    }
    let name_of = |names: &mut Names, ni: u32| -> Option<NameId> {
        let &g = root.gcthings.get(ni as usize)?;
        if g.is_other() {
            return None;
        }
        if let SourceObject::String(s) = source.object(g) {
            Some(names.intern(s))
        } else {
            None
        }
    };
    let mut stack: Vec<Option<K>> = Vec::new();
    let mut known: HashMap<NameId, K> = HashMap::default();
    let mut out: Vec<(NameId, u64)> = Vec::new();
    let mut seen: HashSet<NameId> = HashSet::default();
    // A root-script rewrite the walk cannot prove equal to the fused
    // literal (a non-constant value, or a different constant) means the
    // fuse blows at that write and every later read runs the disarmed
    // arm forever -- the fuse table must only hold names that stay
    // armed. `written_elsewhere` below covers other scripts; this covers
    // the root's own `var X = 0; ... X++` shape (earley's counters).
    let mut poisoned: HashSet<NameId> = HashSet::default();
    let mut p = root.parser();
    loop {
        let before = p.remaining();
        let Some(op) = p.next_op() else { break };
        let len = op.len();
        use JSOp::*;
        match op {
            Zero => stack.push(Some(K::Number(0.0))),
            One => stack.push(Some(K::Number(1.0))),
            Int8 => stack.push(p.next_int8().map(|v| K::Number(f64::from(v)))),
            Uint16 => stack.push(p.next_uint16().map(|v| K::Number(f64::from(v)))),
            Uint24 => stack.push(p.next_uint24().map(|v| K::Number(v as f64))),
            Int32 => stack.push(p.next_int32().map(|v| K::Number(f64::from(v)))),
            Double => stack.push(p.next_uint64().map(|b| K::Number(f64::from_bits(b)))),
            True => stack.push(Some(K::Boolean(true))),
            False => stack.push(Some(K::Boolean(false))),
            Null => stack.push(Some(K::Null)),
            Undefined => stack.push(Some(K::Undefined)),
            GetGName => {
                let k = p
                    .next_uint32()
                    .and_then(|ni| name_of(names, ni))
                    .and_then(|n| known.get(&n).copied());
                stack.push(k);
            }
            SetGName | StrictSetGName => {
                let name = p.next_uint32().and_then(|ni| name_of(names, ni));
                let val = stack.pop().flatten();
                stack.pop();
                if let Some(n) = name {
                    match val {
                        Some(k) => {
                            if seen.insert(n) {
                                if !poisoned.contains(&n) {
                                    out.push((n, k.boxed_bits()));
                                }
                            } else if out
                                .iter()
                                .any(|&(m, bits)| m == n && bits != k.boxed_bits())
                            {
                                poisoned.insert(n);
                                out.retain(|&(m, _)| m != n);
                            }
                            known.insert(n, k);
                        }
                        None => {
                            known.remove(&n);
                            poisoned.insert(n);
                            out.retain(|&(m, _)| m != n);
                        }
                    }
                }
                stack.push(val);
            }
            BitOr | BitAnd | BitXor | Lsh | Rsh | Ursh => {
                let b = as_i32(stack.pop().flatten());
                let a = as_i32(stack.pop().flatten());
                let r = a.zip(b).map(|(a, b)| match op {
                    BitOr => a | b,
                    BitAnd => a & b,
                    BitXor => a ^ b,
                    Lsh => a.wrapping_shl(b as u32 & 31),
                    Rsh => a.wrapping_shr(b as u32 & 31),
                    _ => ((a as u32) >> (b as u32 & 31)) as i32,
                });
                // Ursh of a negative yields a >2^31 unsigned value; keep it
                // only when it stays in i32 range (as_i32 rejected it anyway).
                stack.push(r.map(|v| K::Number(f64::from(v))));
            }
            BitNot => {
                let a = as_i32(stack.pop().flatten());
                stack.push(a.map(|v| K::Number(f64::from(!v))));
            }
            Add | Sub | Mul | Div => {
                let b = stack.pop().flatten();
                let a = stack.pop().flatten();
                let r = match (a, b) {
                    (Some(K::Number(x)), Some(K::Number(y))) => Some(K::Number(match op {
                        Add => x + y,
                        Sub => x - y,
                        Mul => x * y,
                        _ => x / y,
                    })),
                    _ => None,
                };
                stack.push(r);
            }
            Neg => {
                let a = stack.pop().flatten();
                stack.push(match a {
                    Some(K::Number(x)) => Some(K::Number(-x)),
                    _ => None,
                });
            }
            Goto | JumpIfFalse | JumpIfTrue | And | Or | Coalesce | Case | Default
            | TableSwitch | JumpTarget | LoopHead | Return | RetRval | Throw | ThrowWithStack
            | ThrowMsg => stack.clear(),
            _ => {
                match op.nuses() {
                    Some(n) => {
                        for _ in 0..n {
                            stack.pop();
                        }
                    }
                    None => stack.clear(),
                }
                for _ in 0..op.ndefs() {
                    stack.push(None);
                }
            }
        }
        let consumed = before - p.remaining();
        let need = len as usize;
        if consumed < need && p.advance(need - consumed).is_none() {
            break;
        }
    }
    // A name any OTHER script writes is not a constant: its fuse blows on
    // the first such write, and every read from then on takes the
    // disarmed arm -- a Side-stepped continuation, i.e. Dirty for the rest
    // of the body (e.g. an asm.js-style module-level global reread in a
    // hot loop). Such a name reads through the guarded slot arm instead.
    let mut written_elsewhere: HashSet<NameId> = HashSet::default();
    for (id, obj) in source.objects() {
        let SourceObject::Script(script) = obj else {
            continue;
        };
        if id == root_id {
            continue;
        }
        let mut p = script.parser();
        loop {
            let before = p.remaining();
            let Some(op) = p.next_op() else { break };
            let len = op.len();
            if matches!(op, JSOp::SetGName | JSOp::StrictSetGName) {
                if let Some(n) = p.next_uint32().and_then(|ni| {
                    let &g = script.gcthings.get(ni as usize)?;
                    if g.is_other() {
                        return None;
                    }
                    match source.object(g) {
                        SourceObject::String(s) => Some(names.intern(s)),
                        _ => None,
                    }
                }) {
                    written_elsewhere.insert(n);
                }
            }
            let consumed = before - p.remaining();
            let need = len as usize;
            if consumed < need && p.advance(need - consumed).is_none() {
                break;
            }
        }
    }
    out.retain(|(n, _)| !written_elsewhere.contains(n));
    out
}

/// No-TI (global-slot guarded): every global name that a compiled script reads
/// or writes by a `GetGName`, `SetGName` or `StrictSetGName`, in
/// first-appearance order -- the binding-id table for the shape-guarded inline
/// accesses.
fn collect_syntactic_gnames(source: &Source, names: &mut Names) -> Vec<NameId> {
    use crate::bytecode::OpcodeVisitor;
    struct Scan<'a> {
        source: &'a Source,
        script: &'a crate::bytecode::Script,
        out: &'a mut Vec<NameId>,
        seen: &'a mut HashSet<NameId>,
        names: &'a mut Names,
    }
    impl Scan<'_> {
        fn add(&mut self, name_index: u32) {
            let Some(&gc) = self.script.gcthings.get(name_index as usize) else {
                return;
            };
            let SourceObject::String(s) = self.source.object(gc) else {
                return;
            };
            let id = self.names.intern(s);
            if self.seen.insert(id) {
                self.out.push(id);
            }
        }
    }
    impl OpcodeVisitor for Scan<'_> {
        fn get_g_name(&mut self, name_index: u32) {
            self.add(name_index);
        }
        fn set_g_name(&mut self, name_index: u32) {
            self.add(name_index);
        }
        fn strict_set_g_name(&mut self, name_index: u32) {
            self.add(name_index);
        }
    }
    let mut out = Vec::new();
    let mut seen = HashSet::default();
    for (_, obj) in source.objects() {
        let SourceObject::Script(script) = obj else {
            continue;
        };
        script.parser().visit(Scan {
            source,
            script,
            out: &mut out,
            seen: &mut seen,
            names,
        });
    }
    out
}

/// The rows of `syn_gnames` whose name some script declares with a top-level
/// `let`, `const` or `class`. Each such declaration has an `InitGLexical`.
fn collect_lexical_gnames(source: &Source, syn_gnames: &HashMap<NameId, u32>, names: &Names) -> HashSet<u32> {
    use crate::bytecode::OpcodeVisitor;
    struct Scan<'a> {
        source: &'a Source,
        script: &'a crate::bytecode::Script,
        syn_gnames: &'a HashMap<NameId, u32>,
        names: &'a Names,
        out: &'a mut HashSet<u32>,
    }
    impl OpcodeVisitor for Scan<'_> {
        fn init_g_lexical(&mut self, name_index: u32) {
            let Some(&gc) = self.script.gcthings.get(name_index as usize) else {
                return;
            };
            if let SourceObject::String(s) = self.source.object(gc) {
                let id = self.names.lookup(s.chars());
                self.out.extend(id.and_then(|n| self.syn_gnames.get(&n)));
            }
        }
    }
    let mut out = HashSet::default();
    for (_, obj) in source.objects() {
        if let SourceObject::Script(script) = obj {
            let out = &mut out;
            script.parser().visit(Scan { source, script, syn_gnames, names, out });
        }
    }
    out
}

/// The reads of a path of one to `PATH_NAMES_MAX` properties from a global
/// (`A.b.c`): the index of each one's path cell, by the site of its last
/// `GetProp`, the number of cells, and the globals. Reads of one path share a
/// cell. Not from `Math`, whose functions calls recognize by the read.
fn collect_paths(source: &Source) -> (HashMap<Site, u32>, u32, HashSet<&JsString>) {
    use crate::bytecode::{JSOp, OpcodeVisitor};
    use crate::ids::Pc;
    struct Scan<'s, 'a> {
        source: &'s Source,
        sid: ScriptId,
        script: &'s crate::bytecode::Script,
        cells: &'a mut HashMap<Vec<&'s JsString>, u32>,
        sites: &'a mut HashMap<Site, u32>,
        pc: Pc,
        /// The global and the properties read so far, if the value of the last
        /// one is on top of the stack.
        path: Vec<&'s JsString>,
        /// Whether `path` has no cell yet. It needs one if the next op doesn't
        /// extend it.
        pending: bool,
    }
    impl<'s> Scan<'s, '_> {
        fn name(&self, index: u32) -> Option<&'s JsString> {
            match self.source.object(*self.script.gcthings.get(index as usize)?) {
                SourceObject::String(s) => Some(s),
                _ => None,
            }
        }
        fn flush(&mut self) {
            if std::mem::take(&mut self.pending) {
                let n = u32::try_from(self.cells.len()).unwrap();
                let i = *self.cells.entry(self.path.clone()).or_insert(n);
                self.sites.insert(Site::new(self.sid, self.pc), i);
            }
        }
    }
    impl OpcodeVisitor for Scan<'_, '_> {
        fn before_op(&mut self, pc: Pc, op: JSOp, _nuses: usize, _ndefs: usize) {
            if op != JSOp::GetProp {
                self.flush();
                if op != JSOp::Dup {
                    self.path.clear();
                }
            }
            self.pc = pc;
        }
        fn get_g_name(&mut self, name_index: u32) {
            let name = self.name(name_index);
            self.path.extend(name.filter(|n| !n.chars().iter().copied().eq("Math".encode_utf16())));
        }
        fn get_prop(&mut self, name_index: u32) {
            if self.path.is_empty() {
                return;
            }
            match self.name(name_index) {
                Some(n) if self.path.len() <= crate::mir::ops::PATH_NAMES_MAX => {
                    self.path.push(n);
                    self.pending = true;
                }
                _ => {
                    self.path.clear();
                    self.pending = false;
                }
            }
        }
    }
    let (mut cells, mut sites) = (HashMap::default(), HashMap::default());
    for (id, obj) in source.objects() {
        let SourceObject::Script(script) = obj else {
            continue;
        };
        let mut scan = script.parser().visit(Scan {
            source,
            sid: ScriptId::new(id.id()),
            script,
            cells: &mut cells,
            sites: &mut sites,
            pc: Pc::new(0),
            path: vec![],
            pending: false,
        });
        scan.flush();
    }
    let n = u32::try_from(cells.len()).unwrap();
    (sites, n, cells.keys().map(|path| path[0]).collect())
}

/// The in-module pieces every Helpers needs regardless of environment.
pub struct HelperPrebuilt {
    pub mem: waffle::Memory,
    pub ta_get_poly: Func,
    pub ta_set_poly: Func,
    pub ic_get_poly: Func,
    pub ic_set_cold: Func,
    pub elem_mega_get: Func,
    pub elem_mega_set_probe: Func,
    pub call_classify: Func,
    pub construct_classify: Func,
    pub elem_append_check: Func,
    pub night_abi_sig: waffle::Signature,
    pub indirect_table: Table,
    pub direct_call_stub: Func,
    pub night_abi_sig2: waffle::Signature,
    pub direct_call_stub2: Func,
    pub regex_matcher_sig: waffle::Signature,
    pub native_sig: waffle::Signature,
}

/// The baked cell/region base addresses the translator embeds.
pub struct HelperBases {
    pub global_slots_base: u32,
    pub prop_ic_base: u32,
    pub mega_set_base: u32,
    pub accessor_cache_base: u32,
    pub prop_ic_gen_base: u32,
    pub this_cells_base: u32,
    pub this_slots_base: u32,
    pub mega_get_base: u32,
    pub fn_class_slot: u32,
    pub static_strings_slot: u32,
    pub atom_table_slot: u32,
    pub nursery_pos_slot: u32,
    pub nursery_end_slot: u32,
    pub str_ccat_cell: u32,
    pub str_cat_cell: u32,
    pub str_fcc_cell: u32,
    pub str_fuse_addr_slot: u32,
    pub array_class_slot: u32,
    pub args_class_base: u32,
    pub strlit_slot: u32,
    pub private_cells_base: u32,
    pub builtin_cells_base: u32,
    pub math_natives_base: u32,
    pub append_cache_base: u32,
    pub ta_class_base: u32,
    pub global_vals_base: u32,
}

/// Build the translator Helpers, resolving each engine-helper reference
/// through `resolve` (production: an export lookup in the merged module;
/// in-process batches: a pushed function import).
pub fn resolve_helpers(
    m: &mut Module,
    resolve: &mut dyn FnMut(&mut Module, &str) -> Result<Func, String>,
    pre: HelperPrebuilt,
    bases: HelperBases,
) -> Result<translate::Helpers, String> {
    Ok(translate::Helpers {
        mem: pre.mem,
        ta_get_poly: pre.ta_get_poly,
        ta_set_poly: pre.ta_set_poly,
        ic_get_poly: pre.ic_get_poly,
        ic_set_cold: pre.ic_set_cold,
        prop_set: waffle::entity::EntityRef::invalid(),
        prop_get_pure: waffle::entity::EntityRef::invalid(),
        shared_call: waffle::entity::EntityRef::invalid(),
        shared_new_object: waffle::entity::EntityRef::invalid(),
        shared_new_array: waffle::entity::EntityRef::invalid(),
        shared_new_lambda: waffle::entity::EntityRef::invalid(),
        shared_block_env: [waffle::entity::EntityRef::invalid(); 3],
        accessor_probe: waffle::entity::EntityRef::invalid(),
        lit_init: waffle::entity::EntityRef::invalid(),
        elem_mega_get: pre.elem_mega_get,
        elem_mega_set_probe: pre.elem_mega_set_probe,
        call_classify: pre.call_classify,
        construct_classify: pre.construct_classify,
        elem_append_check: pre.elem_append_check,
        night_abi_sig: pre.night_abi_sig,
        indirect_table: pre.indirect_table,
        direct_call_stub: pre.direct_call_stub,
        night_abi_sig2: pre.night_abi_sig2,
        regex_matcher_sig: pre.regex_matcher_sig,
        native_sig: pre.native_sig,
        direct_call_stub2: pre.direct_call_stub2,
        census: resolve(m, "night_runtime_census").ok(),
        add: resolve(m, "night_runtime_add")?,
        concat: resolve(m, "night_runtime_concat")?,
        call: resolve(m, "night_runtime_call")?,
        call_iter: resolve(m, "night_runtime_call_iter")?,
        native_dispatch: resolve(m, "night_runtime_native_dispatch")?,
        call_intrinsic: resolve(m, "night_runtime_call_intrinsic")?,
        apply_fwd: resolve(m, "night_runtime_apply_fwd")?,
        construct: resolve(m, "night_runtime_construct")?,
        set_property: resolve(m, "night_runtime_set_property")?,
        get_prop_ic_miss: resolve(m, "night_runtime_get_prop_ic_miss")?,
        set_prop_ic_miss: resolve(m, "night_runtime_set_prop_ic_miss")?,
        get_gname: resolve(m, "night_runtime_get_gname")?,
        get_element: resolve(m, "night_runtime_get_element")?,
        set_element: resolve(m, "night_runtime_set_element")?,
        binop: resolve(m, "night_runtime_binop")?,
        compare: resolve(m, "night_runtime_compare")?,
        get_intrinsic: resolve(m, "night_runtime_get_intrinsic")?,
        get_intrinsic_cell: resolve(m, "night_runtime_get_intrinsic_cell")?,
        str_chars_eq: resolve(m, "night_runtime_str_chars_eq")?,
        tonumeric: resolve(m, "night_runtime_tonumeric")?,
        pos: resolve(m, "night_runtime_pos")?,
        neg: resolve(m, "night_runtime_neg")?,
        instanceof_: resolve(m, "night_runtime_instanceof")?,
        del_prop: resolve(m, "night_runtime_del_prop")?,
        arguments_: resolve(m, "night_runtime_arguments")?,
        arguments_env: resolve(m, "night_runtime_arguments_env")?,
        box_nonstrict_this: resolve(m, "night_runtime_box_nonstrict_this")?,
        get_mapped_arg: resolve(m, "night_runtime_get_mapped_arg")?,
        set_mapped_arg: resolve(m, "night_runtime_set_mapped_arg")?,
        in_: resolve(m, "night_runtime_in")?,
        has_own: resolve(m, "night_runtime_has_own")?,
        to_property_key: resolve(m, "night_runtime_to_property_key")?,
        mutate_proto: resolve(m, "night_runtime_mutate_proto")?,
        init_home_object: resolve(m, "night_runtime_init_home_object")?,
        super_base: resolve(m, "night_runtime_super_base")?,
        super_fun: resolve(m, "night_runtime_super_fun")?,
        get_prop_super: resolve(m, "night_runtime_get_prop_super")?,
        get_elem_super: resolve(m, "night_runtime_get_elem_super")?,
        set_prop_super: resolve(m, "night_runtime_set_prop_super")?,
        set_elem_super: resolve(m, "night_runtime_set_elem_super")?,
        tostring: resolve(m, "night_runtime_tostring")?,
        tointeger: resolve(m, "night_runtime_tointeger")?,
        substring: resolve(m, "night_runtime_substring")?,
        pow: resolve(m, "night_runtime_pow")?,
        check_obj_coercible: resolve(m, "night_runtime_check_obj_coercible")?,
        check_class_heritage: resolve(m, "night_runtime_check_class_heritage")?,
        create_generator: resolve(m, "night_runtime_create_generator")?,
        gen_suspend: resolve(m, "night_runtime_gen_suspend")?,
        box_numbers: resolve(m, "night_runtime_box_numbers")?,
        gen_restore: resolve(m, "night_runtime_gen_restore")?,
        gen_check_resume: resolve(m, "night_runtime_gen_check_resume")?,
        gen_closing: resolve(m, "night_runtime_gen_closing")?,
        gen_final: resolve(m, "night_runtime_gen_final")?,
        async_await: resolve(m, "night_runtime_async_await")?,
        async_resolve: resolve(m, "night_runtime_async_resolve")?,
        async_reject: resolve(m, "night_runtime_async_reject")?,
        can_skip_await: resolve(m, "night_runtime_can_skip_await")?,
        maybe_extract_await: resolve(m, "night_runtime_maybe_extract_await")?,
        check_is_obj: resolve(m, "night_runtime_check_is_obj")?,
        check_this: resolve(m, "night_runtime_check_this")?,
        check_lexical: resolve(m, "night_runtime_check_lexical")?,
        throw_set_const: resolve(m, "night_runtime_throw_set_const")?,
        push_lexical_env: resolve(m, "night_runtime_push_lexical_env")?,
        push_class_body_env: resolve(m, "night_runtime_push_class_body_env")?,
        freshen_lexical_env: resolve(m, "night_runtime_freshen_lexical_env")?,
        recreate_lexical_env: resolve(m, "night_runtime_recreate_lexical_env")?,
        init_glexical: resolve(m, "night_runtime_init_glexical")?,
        get_name: resolve(m, "night_runtime_get_name")?,
        bind_name: resolve(m, "night_runtime_bind_name")?,
        get_bound_name: resolve(m, "night_runtime_get_bound_name")?,
        bind_unqualified_name: resolve(m, "night_runtime_bind_unqualified_name")?,
        bind_var: resolve(m, "night_runtime_bind_var")?,
        del_name: resolve(m, "night_runtime_del_name")?,
        push_var_env: resolve(m, "night_runtime_push_var_env")?,
        enter_with: resolve(m, "night_runtime_enter_with")?,
        throw_msg: resolve(m, "night_runtime_throw_msg")?,
        builtin_object: resolve(m, "night_runtime_builtin_object")?,
        builtin_object_cell: resolve(m, "night_runtime_builtin_object_cell")?,
        del_elem: resolve(m, "night_runtime_del_elem")?,
        global_this: resolve(m, "night_runtime_global_this")?,
        regexp: resolve(m, "night_runtime_regexp")?,
        init_prop_getset: resolve(m, "night_runtime_init_prop_getset")?,
        to_boolean: resolve(m, "night_runtime_to_boolean")?,
        typeof_: resolve(m, "night_runtime_typeof")?,
        typeof_eq: resolve(m, "night_runtime_typeof_eq")?,
        regexp_leaf: resolve(m, "night_runtime_regexp_leaf")?,
        regexp_matched: resolve(m, "night_runtime_regexp_matched")?,
        regexp_exec_result: resolve(m, "night_runtime_regexp_exec_result")?,
        regexp_builtin: resolve(m, "night_runtime_regexp_builtin")?,
        constant_strict_eq: resolve(m, "night_runtime_constant_strict_eq")?,
        bind_unqualified_gname: resolve(m, "night_runtime_bind_unqualified_gname")?,
        set_name: resolve(m, "night_runtime_set_name")?,
        new_object: resolve(m, "night_runtime_new_object")?,
        new_array: resolve(m, "night_runtime_new_array")?,
        init_prop: resolve(m, "night_runtime_init_prop")?,
        init_elem: resolve(m, "night_runtime_init_elem")?,
        init_elem_getset: resolve(m, "night_runtime_init_elem_getset")?,
        check_private_field: resolve(m, "night_runtime_check_private_field")?,
        new_private_name: resolve(m, "night_runtime_new_private_name")?,
        adopt_private_names: resolve(m, "night_runtime_adopt_private_names")?,
        env_setup: resolve(m, "night_runtime_env_setup")?,
        get_aliased: resolve(m, "night_runtime_get_aliased")?,
        set_aliased: resolve(m, "night_runtime_set_aliased")?,
        lambda: resolve(m, "night_runtime_lambda")?,
        exception: resolve(m, "night_runtime_exception")?,
        throw: resolve(m, "night_runtime_throw")?,
        throw_with_stack: resolve(m, "night_runtime_throw_with_stack")?,
        get_exception_for_finally: resolve(m, "night_runtime_get_exception_for_finally")?,
        global_decl_instantiation: resolve(m, "night_runtime_global_decl_instantiation")?,
        iter_: resolve(m, "night_runtime_iter")?,
        more_iter: resolve(m, "night_runtime_more_iter")?,
        end_iter: resolve(m, "night_runtime_end_iter")?,
        post_whole_cell: resolve(m, "night_runtime_post_whole_cell")?,
        close_iter_for_exception: resolve(m, "night_runtime_close_iter_for_exception")?,
        symbol: resolve(m, "night_runtime_symbol")?,
        optimize_get_iterator: resolve(m, "night_runtime_optimize_get_iterator")?,
        close_iter: resolve(m, "night_runtime_close_iter")?,
        to_async_iter: resolve(m, "night_runtime_to_async_iter")?,
        spread_call: resolve(m, "night_runtime_spread_call")?,
        optimize_spread_call: resolve(m, "night_runtime_optimize_spread_call")?,
        object: resolve(m, "night_runtime_object")?,
        post_write_barrier: resolve(m, "night_runtime_post_write_barrier")?,
        post_write_barrier_elem: resolve(m, "night_runtime_post_write_barrier_elem")?,
        pre_write_barrier: resolve(m, "night_runtime_pre_write_barrier")?,
        resolve_global_slot_guarded: resolve(m, "night_runtime_resolve_global_slot_guarded")?,
        binding_written: resolve(m, "night_runtime_binding_written")?,
        global_slots_base: bases.global_slots_base,
        prop_ic_base: bases.prop_ic_base,
        mega_set_base: bases.mega_set_base,
        prop_ic_gen_base: bases.prop_ic_gen_base,
        this_cells_base: bases.this_cells_base,
        this_slots_base: bases.this_slots_base,
        mega_get_base: bases.mega_get_base,
        fn_class_slot: bases.fn_class_slot,
        static_strings_slot: bases.static_strings_slot,
        atom_table_slot: bases.atom_table_slot,
        nursery_pos_slot: bases.nursery_pos_slot,
        nursery_end_slot: bases.nursery_end_slot,
        str_ccat_cell: bases.str_ccat_cell,
        str_cat_cell: bases.str_cat_cell,
        str_fcc_cell: bases.str_fcc_cell,
        str_fuse_addr_slot: bases.str_fuse_addr_slot,
        // The TA-clasp table's 4-byte alignment pad (9*4 = 36, padded to 40)
        // holds the HasSeenObjectEmulateUndefinedFuse word address; NightRuntime
        // startup mirrors this offset.
        dda_fuse_addr_slot: bases.ta_class_base + shape::TA_CLASS_DDA_FUSE_OFF,
        // The args-metadata block's tail pad (+12) holds the night-owned
        // dynamic-code fuse word; NightRuntime startup mirrors this offset.
        // (This pad is the free word here, so using it costs no ABI change.)
        array_class_slot: bases.array_class_slot,
        args_class_base: bases.args_class_base,
        strlit_slot: bases.strlit_slot,
        private_cells_base: bases.private_cells_base,
        builtin_cells_base: bases.builtin_cells_base,
        math_natives_base: bases.math_natives_base,
        append_cache_base: bases.append_cache_base,
        accessor_cache_base: bases.accessor_cache_base,
        ta_class_base: bases.ta_class_base,
        math_unary: resolve(m, "night_runtime_math_unary")?,
        math_pow: resolve(m, "night_runtime_math_pow")?,
        fmod: resolve(m, "night_runtime_fmod")?,
        global_vals_base: bases.global_vals_base,
        create_this: resolve(m, "night_runtime_create_this")?,
        rest: resolve(m, "night_runtime_rest")?,
        array_append: resolve(m, "night_runtime_array_append")?,
        implicit_this: resolve(m, "night_runtime_implicit_this")?,
        check_this_reinit: resolve(m, "night_runtime_check_this_reinit")?,
        check_return: resolve(m, "night_runtime_check_return")?,
        obj_with_proto: resolve(m, "night_runtime_obj_with_proto")?,
        fun_with_proto: resolve(m, "night_runtime_fun_with_proto")?,
        set_fun_name: resolve(m, "night_runtime_set_fun_name")?,
        bigint: resolve(m, "night_runtime_bigint")?,
        non_syntactic_global_this: resolve(m, "night_runtime_non_syntactic_global_this")?,
        set_intrinsic: resolve(m, "night_runtime_set_intrinsic")?,
        env_callee: resolve(m, "night_runtime_env_callee")?,
        eval: resolve(m, "night_runtime_eval")?,
        spread_eval: resolve(m, "night_runtime_spread_eval")?,
        dynamic_import: resolve(m, "night_runtime_dynamic_import")?,
        import_meta: resolve(m, "night_runtime_import_meta")?,
        get_import: resolve(m, "night_runtime_get_import")?,
        add_disposable: resolve(m, "night_runtime_add_disposable")?,
        take_dispose_capability: resolve(m, "night_runtime_take_dispose_capability")?,
        create_suppressed_error: resolve(m, "night_runtime_create_suppressed_error")?,
        resume: resolve(m, "night_runtime_resume")?,
        gen_next_stage: resolve(m, "night_runtime_gen_next_stage")?,
        gen_next_finish: resolve(m, "night_runtime_gen_next_finish")?,
        gen_is_closing: resolve(m, "night_runtime_gen_is_closing")?,
        mir_stress: resolve(m, "night_runtime_mir_stress")?,
        #[cfg(feature = "check-types")]
        check_types: resolve(m, "night_runtime_check_types")?,
        slots_covered: resolve(m, "night_runtime_slots_covered")?,
        ctor_stamp: resolve(m, "night_runtime_ctor_stamp")?,
        ctor_restamp: resolve(m, "night_runtime_ctor_restamp")?,
        init_field: resolve(m, "night_runtime_init_field")?,
        elem_grow: resolve(m, "night_runtime_elem_grow")?,
        get_prop_pure: resolve(m, "night_runtime_get_prop_pure")?,
        get_base_prop_pure: resolve(m, "night_runtime_get_base_prop_pure")?,
        set_prop_pure: resolve(m, "night_runtime_set_prop_pure")?,
        to_primitive_pure: resolve(m, "night_runtime_to_primitive_pure")?,
        get_elem_pure: resolve(m, "night_runtime_get_elem_pure")?,
        iter_start: resolve(m, "night_runtime_iter_start")?,
        iter_step: resolve(m, "night_runtime_iter_step")?,
        set_elem_pure: resolve(m, "night_runtime_set_elem_pure")?,
        new_this: resolve(m, "night_runtime_new_this")?,
        new_this_init: resolve(m, "night_runtime_new_this_init")?,
        method_arm: resolve(m, "night_runtime_method_arm")?,
        path_arm: resolve(m, "night_runtime_path_arm")?,
    })
}

/// Analysis-prepass outputs plus the derived pre-translation address blocks:
/// the likely-facts inputs and tx maps the translator consumes, and every
/// baked base address (`HelperBases` derives from these).
pub struct EnvLayout {
    pub syn_gname_names: Vec<NameId>,
    pub syn_gnames: HashMap<NameId, u32>,
    /// The binding rows expected in the global lexical environment
    /// (`collect_lexical_gnames`).
    pub lexical_gnames: HashSet<u32>,
    /// The rows of `syn_gnames` that a path cell's path starts from.
    pub path_roots: HashSet<u32>,
    /// Per binding row, the script of the function the analysis predicts
    /// it holds (`gname_fns`) and that script's address: the runtime arms
    /// the binding's value fuse to its predicted state (3) only while the
    /// binding holds a function of that script.
    pub binding_preds: HashMap<u32, (ScriptId, u32)>,
    /// Per property-read site with a predicted method (`method_sites`),
    /// its cell; the cells' region.
    pub method_sites_tx: HashMap<Site, translate::MethodSiteIn>,
    pub method_cells_base: u32,
    pub method_cells_len: u32,
    /// The path cells, which follow the method cells in their region
    /// (`collect_paths`).
    pub path_sites_tx: HashMap<Site, u32>,
    pub closed_layouts_tx: HashSet<u32>,
    /// The analysis output, carried whole: every table the translator reads
    /// unchanged lives here rather than as a renamed copy below.
    pub facts: LikelyFacts,
    /// Field-name rows per layout key: the view most layout consumers want.
    pub likely_class_layouts: HashMap<LayoutKey, Vec<NameId>>,
    pub fused_list: Vec<(NameId, u64)>,
    pub stamp_ctors_tx: HashMap<ScriptId, translate::StampCtorIn>,
    /// Object-literal stamp sites (site -> layout id), fixed-slot rows only.
    pub lit_stamps_tx: HashMap<Site, u32>,
    /// Object-literal sites -> row length, capped at the 16 fixed slots.
    pub lit_nslots_tx: HashMap<Site, u32>,
    /// Per atom: prefix-closed (layout k+1, predicted byte offset) pairs
    /// for the unknown-receiver add arms' runtime key check.
    pub layout_addpred_tx: HashMap<NameId, Vec<translate::AddPred>>,
    pub ctor_nslots_tx: HashMap<ScriptId, u32>,
    pub deleg_restamps_tx: HashMap<ScriptId, translate::StampCtorIn>,
    pub arg_restamps_tx: HashMap<ScriptId, (u32, translate::StampCtorIn)>,
    pub local_restamps_tx: HashMap<Site, (u32, translate::StampCtorIn)>,
    pub restamp_keys_tx: Vec<(u32, u32)>,
    pub construct_sites_tx: HashMap<Site, translate::StampCtorIn>,
    pub this_layouts_tx: HashMap<ScriptId, translate::ThisLayoutIn>,
    pub prop_sites_tx: HashMap<Site, translate::PropSiteIn>,
    pub layout_field_types_tx: HashMap<StampKey, HashMap<NameId, Claim>>,
    pub fused_gnames_tx: HashMap<NameId, translate::FusedGname>,
    pub ctor_layout_id: HashMap<LayoutKey, u32>,
    pub layout_ctors: Vec<LayoutKey>,
    pub layout_mode: u32,
    pub num_global_bindings: usize,
    pub global_slots_base: u32,
    pub global_vals_base: u32,
    pub prop_ic_gen_base: u32,
    pub fn_class_slot: u32,
    pub static_strings_slot: u32,
    pub atom_table_slot: u32,
    pub nursery_pos_slot: u32,
    pub nursery_end_slot: u32,
    pub str_ccat_cell: u32,
    pub str_cat_cell: u32,
    pub str_fcc_cell: u32,
    pub str_fuse_addr_slot: u32,
    pub array_class_slot: u32,
    pub builtin_cells_base: u32,
    pub ta_class_base: u32,
    pub args_class_base: u32,
    pub strlit_slot: u32,
    pub private_cells_base: u32,
    pub this_cells_base: u32,
    pub this_slots_base: u32,
    pub gname_fuse_base: u32,
    pub mega_get_base: u32,
    pub mega_set_base: u32,
    pub math_natives_base: u32,
    pub append_cache_base: u32,
    pub accessor_cache_base: u32,
    pub prop_ic_base: u32,
}

impl EnvLayout {
    pub fn helper_bases(&self) -> HelperBases {
        HelperBases {
            global_slots_base: self.global_slots_base,
            prop_ic_base: self.prop_ic_base,
            mega_set_base: self.mega_set_base,
            prop_ic_gen_base: self.prop_ic_gen_base,
            this_cells_base: self.this_cells_base,
            this_slots_base: self.this_slots_base,
            mega_get_base: self.mega_get_base,
            fn_class_slot: self.fn_class_slot,
            static_strings_slot: self.static_strings_slot,
            atom_table_slot: self.atom_table_slot,
            nursery_pos_slot: self.nursery_pos_slot,
            nursery_end_slot: self.nursery_end_slot,
            str_ccat_cell: self.str_ccat_cell,
            str_cat_cell: self.str_cat_cell,
            str_fcc_cell: self.str_fcc_cell,
            str_fuse_addr_slot: self.str_fuse_addr_slot,
            array_class_slot: self.array_class_slot,
            args_class_base: self.args_class_base,
            strlit_slot: self.strlit_slot,
            private_cells_base: self.private_cells_base,
            builtin_cells_base: self.builtin_cells_base,
            math_natives_base: self.math_natives_base,
            append_cache_base: self.append_cache_base,
            accessor_cache_base: self.accessor_cache_base,
            ta_class_base: self.ta_class_base,
            global_vals_base: self.global_vals_base,
        }
    }
}

/// Run the analysis prepass and compute the derived address blocks starting
/// at `base` (production: the runtime module's initial memory end).
pub fn layout_env(
    source: &Source,
    root_id: SourceObjectId,
    base: u32,
    opts: &Options,
) -> Result<EnvLayout, String> {
    // Reserve the `gGlobalSlots` region (one 8-byte `[entry, shape]` row
    // per resolvable global binding; the guarded path checks `shape`) at the
    // Current memory end, before the blob/patch/atom/binding-name data segments
    // are appended below. It carries no data segment, so it stays
    // zero-initialized == all-unresolved; the reactor lazily fills it on first
    // access. The translator bakes `global_slots_base + 8*binding_id` as the
    // inline-read address, so the base must be known before translation. The
    // binding table is the syntactic gname set (pre-scanned here, so the count
    // -- and hence the property-IC base below -- is known before translation).
    // The compilation's one string table. Seeded by the syntactic scans
    // here, filled by the analysis, and finally owned by the `AtomTable`:
    // every name crosses the analysis/translator boundary as a `NameId`
    // rather than as a copy of its code units.
    let mut names = Names::default();
    let syn_gname_names: Vec<NameId> = collect_syntactic_gnames(source, &mut names);
    let syn_gnames: HashMap<NameId, u32> = syn_gname_names
        .iter()
        .enumerate()
        .map(|(i, &n)| (n, u32::try_from(i).unwrap()))
        .collect();
    let lexical_gnames = collect_lexical_gnames(source, &syn_gnames, &names);
    let (path_sites, path_cells, roots) = collect_paths(source);
    let path_roots = roots
        .into_iter()
        .filter_map(|n| syn_gnames.get(&names.lookup(n.chars())?).copied())
        .collect();
    // The live global's own property names join the string table here, ahead
    // of the analysis: their ids (and so the table's numbering) are fixed
    // before anything else interns.
    if let Some(g) = source.global_object {
        if let SourceObject::Object(ObjectData { properties, .. }) = source.object(g) {
            for (k, _) in properties {
                if k.is_other() {
                    continue;
                }
                if let SourceObject::String(s) = source.object(*k) {
                    names.intern(s);
                }
            }
        }
    }
    let likely_fns = collect_likely_gname_fns(source, root_id, &mut names);
    // Fused constant globals (predicted literal + runtime-armed fuse). Read
    // off the root script's bytecode, so it needs nothing from the analysis
    // -- and it interns into the table before that is handed over.
    let fused_list: Vec<(NameId, u64)> = collect_fused_gnames(source, root_id, &mut names);
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} fused constant global(s)", fused_list.len());
    }
    if opts.diagnostics.stats {
        crate::diag_line!(
            "night: {} likely-callee global function(s)",
            likely_fns.len()
        );
    }
    // The likely-facts analysis (see likelier/): per-site predictions the
    // guarded fast-path arms consume. Passed onward whole -- the translator
    // reads `LikelyFacts` directly rather than through a re-named copy of
    // every table.
    let facts = crate::likelier::analyze(source, &likely_fns, opts, names);
    if let Some(path) = &opts.diagnostics.facts {
        crate::likelier::dump::dump_facts(&facts, path);
    }
    if opts.diagnostics.stats {
        crate::diag_line!(
            "night: likely analysis: {} classes, {} constraints, {} call sites, \
                 {} this-layouts, {} class layouts, {} prop sites, {} ctor stamps, \
                 {} ta sites",
            facts.n_classes,
            facts.n_cons,
            facts.call_sites.len(),
            facts.this_layouts.len(),
            facts.classes.len(),
            facts.prop_sites.len(),
            facts.ctor_stamps.len(),
            facts.ta_elem_sites.len()
        );
    }
    // Field-name rows: the view most layout consumers want.
    let likely_class_layouts: HashMap<LayoutKey, Vec<NameId>> = facts
        .classes
        .iter()
        .map(|(&k, c)| (k, c.fields.iter().map(|f| f.name).collect()))
        .collect();
    // Fullword/dims mask union: the typed tier upgrades the wmask-starved
    // positions.
    let fullword_masks = true;
    let num_global_bindings = syn_gname_names.len();
    let global_slots_base = base;
    // Per binding: an 8-byte row [entry, shape] plus (after all rows) a
    // 16-byte value-fuse cell [bits u64][fuseWord u32][pad] (armed by
    // the resolve leaf when the value is tenured, blown by the compiled
    // global write paths on a value change).
    let global_slots_size = num_global_bindings * 24;
    let global_vals_base = u32::try_from(base as usize + num_global_bindings * 8)
        .map_err(|_| "global vals base exceeds 32-bit memory".to_string())?;

    // Reserve the inline property-IC region right after `gGlobalSlots`. Its
    // base only depends on `gGlobalSlots` (known here), so the translator can
    // bake `prop_ic_base + cacheIdx*stride + way*20` as inline-load addresses;
    // its size (`prop_cache_count * stride`) is known only after translation, so
    // the data segments below shift past it then (like the blob offsets). One
    // leading `u32` is the major-GC generation counter (`prop_ic_gen_base`); the
    // per-site ways follow. The region carries no data segment -> zero-init ==
    // every way empty, generation 0.
    let prop_ic_gen_base = global_slots_base + global_slots_size as u32;
    // Startup-written host-constant slots (filled by `night_runtime_run_main`, which
    // can take the addresses the AOT'd module cannot embed):
    //   +8:  &js::FunctionClass          (inline callee classify)
    //   +12: &js::ExtendedFunctionClass  (inline callee classify)
    //   +16: StaticStrings unit-string table base (inline string s[i])
    //   +20: the literal-atom table base (JSAtom* per atom id; JSOp::String)
    //   +24: address of the nursery's position_ word (inline alloc; 0 =
    //        nursery object allocation disabled)
    //   +28: address of the nursery's currentEnd_ word
    //   +32: boxed bits (u64) of the original String.prototype.charCodeAt
    //        (inline string-method call guard; 0 = unarmed; GC re-arms)
    //   +40: boxed bits (u64) of the original String.prototype.charAt
    //   +48: boxed bits (u64) of the original String.fromCharCode
    //   +56: address of OptimizeStringCharOpsFuse's guard word (0 == fuse
    //        intact; the reactor points it at a permanently-popped word when
    //        the fuse is unavailable)
    //   +60: &js::ArrayObject::class_ (startup-written; the inline
    //        array-length arm's clasp compare)
    let fn_class_slot = prop_ic_gen_base + shape::HOST_FN_CLASS_OFF;
    let static_strings_slot = prop_ic_gen_base + shape::HOST_STATIC_STRINGS_OFF;
    let atom_table_slot = prop_ic_gen_base + shape::HOST_ATOM_TABLE_OFF;
    let nursery_pos_slot = prop_ic_gen_base + shape::HOST_NURSERY_POS_OFF;
    let nursery_end_slot = prop_ic_gen_base + shape::HOST_NURSERY_END_OFF;
    let str_ccat_cell = prop_ic_gen_base + shape::HOST_STR_CHAR_CODE_AT_OFF;
    let str_cat_cell = prop_ic_gen_base + shape::HOST_STR_CHAR_AT_OFF;
    let str_fcc_cell = prop_ic_gen_base + shape::HOST_STR_FROM_CHAR_CODE_OFF;
    let str_fuse_addr_slot = prop_ic_gen_base + shape::HOST_STR_CHAR_OPS_FUSE_OFF;
    // +60: &js::ArrayObject::class_ (startup-written; the inline
    // array-length arm's clasp compare).
    let array_class_slot = prop_ic_gen_base + shape::HOST_ARRAY_CLASS_OFF;
    // +64..+248: builtin callee-identity cells (u64 boxed bits of the
    // pristine builtin, 0 = unarmed; armed at startup, re-armed after every
    // major GC from PersistentRooted). Index order is translate::BC_*.
    let builtin_cells_base = prop_ic_gen_base + shape::HOST_BUILTIN_CELLS_OFF;
    // Likely `this`-layout guard cells: one `[shape u32, gen u32]` per
    // layout script, zero-init (0 = unvalidated; the C++ validator fills a
    // real shape word or the invalid sentinel 1). Sits before the prop-IC
    // ways so its base is known pre-translation.
    let mut layout_ctors: Vec<LayoutKey> = facts.classes.keys().copied().collect();
    layout_ctors.sort_unstable();
    let ctor_layout_id: HashMap<LayoutKey, u32> = layout_ctors
        .iter()
        .enumerate()
        .map(|(i, &c)| (c, u32::try_from(i).unwrap()))
        .collect();
    // TA-clasp table: 9 startup-written fixed-length typed-array class
    // pointers (element kind 1..=9 at index kind-1), the inline typed-array
    // read arm's clasp identity guard. 9*4=36 bytes padded to 40 for 8-byte
    // alignment of the following this-cells; the pad word (+36) holds the
    // HasSeenObjectEmulateUndefinedFuse word address (Helpers::
    // dda_fuse_addr_slot). Mirrored in NightRuntime startup.
    let ta_class_base = builtin_cells_base + shape::BUILTIN_CELL_BYTES * shape::BUILTIN_CELL_COUNT;
    // Startup-written arguments-object inline metadata right after the TA-clasp
    // table (16 bytes, 8-aligned): [mapped class @0, unmapped class @4,
    // ArgumentsData::offsetOfArgs() @8, pad @12]. The clasp pair guards the
    // inline `arguments.length` / `arguments[i]` arms; the offset locates the
    // element Value array off `data()`. Mirrored in NightRuntime startup.
    let args_class_base = ta_class_base + shape::TA_CLASS_BLOCK_BYTES;
    // Inline string-literal block (32 bytes; see Helpers::strlit_slot):
    // emptyString slot + the thin/fat replay triples. Startup-armed /
    // helper-filled by the reactor, which mirrors this offset
    // (prop_ic_gen_base + 64 + 8*BC_COUNT + 40 + 16).
    let strlit_slot = args_class_base + shape::ARGS_CLASS_BLOCK_BYTES;
    // A cell per private name (`PrivateName::index`) with its symbol as a boxed
    // value, or 0 until the runtime has one.
    let private_cells_base = strlit_slot + translate::STRLIT_BLOCK_BYTES;
    let this_cells_base = private_cells_base + 8 * u32::try_from(facts.private_names.len()).unwrap();
    let cell_of = |ctor: LayoutKey| this_cells_base + 8 * ctor_layout_id[&ctor];
    // Observed-slot layout table: one row per layout directly after the
    // guard cells -- u32 published-count (high bit = NONPOS flag) + 16 x
    // u16 observed slots (stride 40). Zero-init = unpublished; the
    // validator fills a row once and later revalidations must match it
    // (see NightRuntime). Layout validation mode (the blob flags word keeps the
    // validator and the compiled arms in lockstep): 2 = Option-C dual stamp
    // (positional match -> plain stamp + immediates, order mismatch ->
    // observed row + NONPOS stamp + table sub-arm).
    // Bit 8: the TYPES bit means every field holds its predicted type, any
    // type (MIR.md §4.6; the MIR and baseline tiers), so the runtime's set
    // helpers may keep it by the field claims serialized with the table.
    let layout_mode: u32 = 2 | LAYOUT_ANY_TYPES;
    let this_slots_base = this_cells_base + 8 * u32::try_from(layout_ctors.len()).unwrap();
    let masks_of = |ctor: LayoutKey| -> Vec<Claim> {
        facts.classes[&ctor]
            .fields
            .iter()
            .map(|f| {
                Claim::of_prims(if fullword_masks {
                    f.typed_prims
                } else {
                    f.prims
                })
            })
            .collect()
    };
    // Ctor-epilogue class-idx stamps: one per layout ctor; the stamped u16
    // index is `layout_id + 1` (0 = no likely class), so the id space must
    // fit a u16.
    // Bit 15 of the stamped idx half is the NONPOS flag, so the
    // id space is one bit narrower than the u16.
    assert!(
        layout_ctors.len() < LayoutKey::LIMIT as usize,
        "layout id space exceeds 15 bits"
    );
    // The early-key field is the narrower ceiling: a key past it is
    // stamped keyless (sized, SLOTS-unseeded), a perf effect only. Logged
    // so a corpus run confirms the headroom.
    if layout_ctors.len() >= EARLY_KEY_MAX as usize {
        log::warn!(
            "night: {} layout keys exceeds the {} early-key ceiling -- \
             the overflow stamps keyless",
            layout_ctors.len(),
            EARLY_KEY_MAX
        );
    }
    // One stamp descriptor per layout key; ctor-return sites and literal
    // sites both resolve through it (merged sibling ctors share a key).
    // Byte-offset add-check bound per layout key: the longest prefix over
    // every clump member extending this layout (self included). Also
    // serialized into the layout blob so the runtime can fill the static
    // bound table (the retired guard cells' region) at install.
    let ext_bound_of = |key: LayoutKey| -> u32 {
        let fields = &likely_class_layouts[&key];
        let max_len = layout_ctors
            .iter()
            .filter(|&&e| {
                let ef = &likely_class_layouts[&e];
                ef.len() >= fields.len() && ef[..fields.len()] == fields[..]
            })
            .map(|&e| facts.classes[&e].fields.len())
            .max()
            .unwrap_or(fields.len());
        translate::FIXED_SLOTS_BASE + 8 * u32::try_from(max_len).unwrap()
    };
    let stamp_in_of_key: HashMap<LayoutKey, translate::StampCtorIn> = layout_ctors
        .iter()
        .map(|&key| {
            let fields = &likely_class_layouts[&key];
            let prefix_keys: Vec<u32> = layout_ctors
                .iter()
                .filter(|&&p| {
                    p != key && {
                        let pf = &likely_class_layouts[&p];
                        !pf.is_empty() && pf.len() < fields.len() && fields[..pf.len()] == pf[..]
                    }
                })
                .map(|&p| ctor_layout_id[&p])
                .collect();
            (
                key,
                translate::StampCtorIn {
                    cell_addr: cell_of(LayoutKey::new(key.get())),
                    layout_id: ctor_layout_id[&key],
                    fields: fields.clone(),
                    masks: masks_of(LayoutKey::new(key.get())),
                    prefix_keys,
                    ext_bound: ext_bound_of(LayoutKey::new(key.get())),
                    closable: facts.closed_layouts.contains(&key),
                },
            )
        })
        .collect();
    let stamp_ctors_tx: HashMap<ScriptId, translate::StampCtorIn> = facts
        .ctor_stamps
        .iter()
        .filter_map(|(&ctor_sid, key)| stamp_in_of_key.get(key).cloned().map(|si| (ctor_sid, si)))
        .collect();
    // Object-literal stamp sites: site -> stamped layout id, gated to rows
    // whose every field sits in a fixed slot (the offset form the claims
    // and the runtime layout tables assume).
    let lit_stamps_tx: HashMap<Site, u32> = facts
        .lit_stamps
        .iter()
        .filter(|(_, key)| likely_class_layouts[key].len() <= 16)
        .map(|(&site, key)| (site, ctor_layout_id[key]))
        .collect();
    // Their allocations' fixed slots: a literal of more fields than the
    // engine's default object kind holds would put the rest in dynamic
    // slots, and the add check clears SLOTS for a predicted field there.
    let lit_nslots_tx: HashMap<Site, u32> = facts
        .lit_stamps
        .iter()
        .map(|(&site, key)| (site, u32::try_from(likely_class_layouts[key].len().min(16)).unwrap()))
        .collect();
    // Per atom: every (layout k+1, predicted byte offset) pair across the
    // corpus, prefix-closed (a receiver keyed/stamped with a prefix layout
    // is adding toward the extension, so the prefix's id predicts the
    // atom at the extension's position too). The unknown-receiver add
    // arms compare the receiver's runtime key against these instead of
    // conservatively clearing SLOTS on every in-prefix add.
    let layout_addpred_tx: HashMap<NameId, Vec<translate::AddPred>> = {
        let mut m: HashMap<NameId, Vec<translate::AddPred>> = HashMap::default();
        for &key in &layout_ctors {
            let fields = &likely_class_layouts[&key];
            let lid = ctor_layout_id[&key];
            for (p, &name) in fields.iter().enumerate() {
                let off = translate::FIXED_SLOTS_BASE + 8 * u32::try_from(p).unwrap();
                let e = m.entry(name).or_default();
                e.push(translate::AddPred {
                    key: LayoutKey::new(lid).stamp(),
                    offset: off,
                });
                for &pk in &stamp_in_of_key[&key].prefix_keys {
                    let plen = likely_class_layouts[&layout_ctors[pk as usize]].len();
                    if plen <= p {
                        e.push(translate::AddPred {
                            key: LayoutKey::new(pk).stamp(),
                            offset: off,
                        });
                    }
                }
            }
        }
        for v in m.values_mut() {
            v.sort_unstable();
            v.dedup();
        }
        m
    };
    // The full-type parallel (MIR's TYPES): each field's predicted type,
    // any type.
    let layout_field_types_tx: HashMap<StampKey, HashMap<NameId, Claim>> = layout_ctors
        .iter()
        .map(|&key| {
            let fields = &facts.classes[&LayoutKey::new(key.get())].fields;
            (
                LayoutKey::new(ctor_layout_id[&key]).stamp(),
                fields.iter().map(|f| (f.name, f.types)).collect(),
            )
        })
        .collect();
    // Construct-site nSlots predictions. Not filtered to stamped ctors:
    // sizing is layout-independent (extra fixed slots are just room), and
    // an empty-prefix two-phase ctor -- an empty `function(){}` plus an init
    // delegate -- carries nslots with no stamp row at all. Clamped to
    // the 16-fixed-slot allocation ceiling (LAY_CAP matches, so this is
    // belt-and-suspenders).
    let ctor_nslots_tx: HashMap<ScriptId, u32> = facts
        .ctor_nslots
        .iter()
        .map(|(&sid, &n)| (sid, n.min(16)))
        .collect();
    // Two-phase construction: init-delegate scripts re-stamp the full
    // layout key at their returns (same stamp descriptor machinery over
    // the full row's key/cell).
    let deleg_restamps_tx: HashMap<ScriptId, translate::StampCtorIn> = facts
        .deleg_restamps
        .iter()
        .filter_map(|(&sid, key)| stamp_in_of_key.get(key).cloned().map(|si| (sid, si)))
        .collect();
    // Formal-receiver fill scripts: the same restamp descriptor, plus
    // which formal's slot holds the object to advance.
    let arg_restamps_tx: HashMap<ScriptId, (u32, translate::StampCtorIn)> = facts
        .arg_restamps
        .iter()
        .filter_map(|(&sid, &(formal, key))| {
            stamp_in_of_key
                .get(&key)
                .cloned()
                .map(|si| (sid, (formal, si)))
        })
        .collect();
    let local_restamps_tx: HashMap<Site, (u32, translate::StampCtorIn)> = facts
        .local_restamps
        .iter()
        .filter_map(|(&site, &(local, key))| {
            stamp_in_of_key
                .get(&key)
                .cloned()
                .map(|si| (site, (local, si)))
        })
        .collect();
    let mut restamp_keys_tx: Vec<(u32, u32)> = deleg_restamps_tx
        .values()
        .chain(arg_restamps_tx.values().map(|(_, si)| si))
        .chain(local_restamps_tx.values().map(|(_, si)| si))
        .flat_map(|si| si.prefix_keys.iter().map(|&p| (p, si.layout_id)))
        .collect();
    restamp_keys_tx.sort_unstable();
    restamp_keys_tx.dedup();
    // Shared-generated-ctor construct sites: per-site stamp descriptors
    // (the site's snapshot-resolved class), consulted where the
    // script-keyed maps miss.
    let construct_sites_tx: HashMap<Site, translate::StampCtorIn> = facts
        .construct_site_keys
        .iter()
        .filter_map(|(&site, key)| stamp_in_of_key.get(key).cloned().map(|si| (site, si)))
        .collect();
    // Per-method frame `this` guards: an exact ctor-class home uses the
    // member's own table; a predictor range home (lo < hi, contiguous ids)
    // uses the group's universal-prefix table.
    let this_layouts_tx: HashMap<ScriptId, translate::ThisLayoutIn> = facts
        .this_layouts
        .iter()
        .filter_map(|(&m, &(lo, hi))| {
            let (fields, masks) = if lo == hi {
                (
                    likely_class_layouts[&lo].clone(),
                    masks_of(LayoutKey::new(lo.get())),
                )
            } else {
                let (f, mk) = facts.group_tables.get(&(lo, hi))?;
                (f.clone(), mk.iter().copied().map(Claim::of_prims).collect())
            };
            Some((
                m,
                translate::ThisLayoutIn {
                    cell_addr: cell_of(LayoutKey::new(lo.get())),
                    layout_id: ctor_layout_id[&lo],
                    hi_layout_id: ctor_layout_id[&hi],
                    fields,
                    masks,
                    init_home: facts.deleg_inits.contains(&m),
                },
            ))
        })
        .collect();
    // ...and per-site class facts for arbitrary receivers (same exact vs
    // range split; the slot indexes the served table either way).
    // An object of a layout can carry TYPES if the layout, and each one it
    // is stamped with on the way there, types a field (`layout_types_bit`).
    let typed = |key: LayoutKey| facts.classes[&key].fields.iter().any(|f| !f.types.is_none());
    let shallow_possible = |key: LayoutKey| {
        typed(key)
            && stamp_in_of_key
                .get(&key)
                .is_none_or(|si| si.prefix_keys.iter().all(|&p| typed(layout_ctors[p as usize])))
    };
    let prop_sites_tx: HashMap<Site, translate::PropSiteIn> = facts
        .prop_sites
        .iter()
        .map(|(&k, &(lo, hi, slot, mask))| {
            // The mask rides the fact from emission: sub-range los are
            // not group los, so recomputing from group tables here would
            // silently drop (or zero) sub-range facts. Fullword/dims mode
            // fills wmask-starved sites from the typed tier (same key
            // range only).
            let mask = if fullword_masks && mask.is_none() {
                facts
                    .typed_sites
                    .get(&k)
                    .filter(|&&(tlo, thi, tm)| tlo == lo && thi == hi && !tm.is_none())
                    .map_or(Claim::NONE, |&(_, _, tm)| tm)
            } else {
                mask
            };
            (
                k,
                translate::PropSiteIn {
                    cell_addr: cell_of(LayoutKey::new(lo.get())),
                    slot: slot.get(),
                    layout_id: ctor_layout_id[&lo],
                    hi_layout_id: ctor_layout_id[&hi],
                    claim: mask,
                    shallow_possible: (lo.get()..=hi.get())
                        .all(|key| shallow_possible(LayoutKey::new(key))),
                },
            )
        })
        .collect();
    // Per-fused-binding fuse words (u32 each; 0 unarmed, 1 armed ==
    // reads fold to the predicted literal, else blown), zero-init.
    let gname_fuse_base = this_slots_base + 40 * u32::try_from(layout_ctors.len()).unwrap();
    let fused_gnames_tx: HashMap<NameId, translate::FusedGname> = fused_list
        .iter()
        .enumerate()
        .map(|(i, &(n, b))| {
            (
                n,
                translate::FusedGname {
                    fuse_addr: gname_fuse_base + 4 * i as u32,
                    boxed: b,
                },
            )
        })
        .collect();
    // The global megamorphic get table (fixed size, so its base is
    // known pre-translation for the inline poly probe; GC-zeroed).
    let mega_get_base = gname_fuse_base + 4 * u32::try_from(fused_list.len()).unwrap();
    // The set-side megamorphic table follows (fixed size, GC-zeroed).
    let mega_set_base = mega_get_base + translate::MEGA_GET_SIZE * translate::MEGA_GET_ENTRY_BYTES;
    // Math native-pointer slots (startup-written JSNative addresses; the
    // math arms' clone-proof callee matches). 4 bytes per MN_* slot.
    let math_natives_base =
        mega_set_base + translate::MEGA_SET_SIZE * translate::MEGA_SET_ENTRY_BYTES;
    let append_cache_base = math_natives_base + 4 * translate::MATH_NATIVE_SLOTS;
    // The (shape, atom)-hashed accessor-call cache (fixed size, GC-zeroed;
    // published through its own region-table slot, ABI v5).
    let accessor_cache_base =
        append_cache_base + translate::APPEND_CACHE_SIZE * translate::APPEND_CACHE_ENTRY_BYTES;
    // Predicted-method cells, one per (receiver layouts, name, script) of
    // the analysis's method sites (zero-init; GC-zeroed). A class
    // constructor's call must throw, so none is predicted.
    let method_cells_base = accessor_cache_base
        + translate::ACCESSOR_CACHE_SIZE * translate::ACCESSOR_CACHE_ENTRY_BYTES;
    let mut method_cell_of: HashMap<(LayoutKey, LayoutKey, NameId, ScriptId), u32> = HashMap::default();
    let mut method_sites: Vec<_> = facts.method_sites.iter().map(|(&s, &v)| (s, v)).collect();
    method_sites.sort_unstable_by_key(|&(s, _)| (s.script, s.pc));
    let method_sites_tx: HashMap<Site, translate::MethodSiteIn> = method_sites
        .into_iter()
        .filter_map(|(site, (lo, hi, name, k))| {
            let script_addr = match source.object(SourceObjectId::new(k.get())) {
                SourceObject::Script(s) if s.addr != 0 && !s.is_class_ctor => s.addr,
                _ => return None,
            };
            let n = u32::try_from(method_cell_of.len()).unwrap();
            let i = *method_cell_of.entry((lo, hi, name, k)).or_insert(n);
            Some((
                site,
                translate::MethodSiteIn {
                    layout_id: *ctor_layout_id.get(&lo)?,
                    hi_layout_id: *ctor_layout_id.get(&hi)?,
                    cell_addr: method_cells_base + shape::METHOD_CELL_BYTES * i,
                    script: k,
                    script_addr,
                },
            ))
        })
        .collect();
    // The layout ids a stamp may make CLOSED (`closed_layouts`).
    let closed_layouts_tx: HashSet<u32> = facts
        .closed_layouts
        .iter()
        .filter_map(|k| ctor_layout_id.get(k).copied())
        .collect();
    // Path cells follow in the same region.
    let path_cells_base = method_cells_base + shape::METHOD_CELL_BYTES * u32::try_from(method_cell_of.len()).unwrap();
    let path_sites_tx = path_sites
        .into_iter()
        .map(|(site, i)| (site, path_cells_base + shape::PATH_CELL_BYTES * i))
        .collect();
    let method_cells_len = path_cells_base + shape::PATH_CELL_BYTES * path_cells - method_cells_base;
    if opts.diagnostics.stats {
        crate::diag_line!(
            "night: {} predicted-method site(s), {} cell(s)",
            method_sites_tx.len(),
            method_cell_of.len()
        );
    }
    let prop_ic_base = method_cells_base + method_cells_len;
    // Bindings with a predicted function (`gname_fns`), by row, with the
    // script's address for the runtime's arm-time test. Not a class
    // constructor: a read typed with its script is called directly
    // (`js_call_proven`), and a class constructor's call must throw.
    let binding_preds: HashMap<u32, (ScriptId, u32)> = syn_gnames
        .iter()
        .filter_map(|(n, &bid)| {
            let &k = facts.gname_fns.get(n)?;
            match source.object(SourceObjectId::new(k.get())) {
                SourceObject::Script(s) if s.addr != 0 && !s.is_class_ctor => Some((bid, (k, s.addr))),
                _ => None,
            }
        })
        .collect();
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} predicted-function global binding(s)", binding_preds.len());
    }
    Ok(EnvLayout {
        syn_gname_names,
        syn_gnames,
        lexical_gnames,
        path_roots,
        binding_preds,
        method_sites_tx,
        method_cells_base,
        method_cells_len,
        path_sites_tx,
        closed_layouts_tx,
        facts,
        likely_class_layouts,
        fused_list,
        stamp_ctors_tx,
        lit_stamps_tx,
        lit_nslots_tx,
        layout_addpred_tx,
        ctor_nslots_tx,
        deleg_restamps_tx,
        arg_restamps_tx,
        local_restamps_tx,
        restamp_keys_tx,
        construct_sites_tx,
        this_layouts_tx,
        prop_sites_tx,
        layout_field_types_tx,
        fused_gnames_tx,
        ctor_layout_id,
        layout_ctors,
        layout_mode,
        num_global_bindings,
        global_slots_base,
        global_vals_base,
        prop_ic_gen_base,
        fn_class_slot,
        static_strings_slot,
        atom_table_slot,
        nursery_pos_slot,
        nursery_end_slot,
        str_ccat_cell,
        str_cat_cell,
        str_fcc_cell,
        str_fuse_addr_slot,
        array_class_slot,
        builtin_cells_base,
        ta_class_base,
        args_class_base,
        strlit_slot,
        private_cells_base,
        this_cells_base,
        this_slots_base,
        gname_fuse_base,
        mega_get_base,
        mega_set_base,
        math_natives_base,
        append_cache_base,
        accessor_cache_base,
        prop_ic_base,
    })
}

/// An extra body ([`translate::ExtraBody`]) between its translation and its
/// placement after the adapters. `body` is set at the end of its chunk.
/// Where a script's baseline body is while its callers are translated.
enum BaselineBody {
    /// The script's only body.
    Main(Func),
    /// The extra body next to a MIR body: an index into the pending extras.
    Extra(usize),
}

/// A baseline body that callers' inlined copies of the script may resume,
/// with what it was built with (`baseline::build_body`).
struct InlineTarget {
    id: SourceObjectId,
    body: BaselineBody,
    /// How many resumes it accepts.
    resumes: usize,
    onramps: Vec<(Pc, Vec<ResumeWord>)>,
}

struct PendingExtra {
    sig: waffle::Signature,
    body: Option<encode::EncodedBody>,
    body_off_patches: Vec<waffle::Value>,
    main_call_patches: Vec<waffle::Value>,
    prop_ic_patches: Vec<(waffle::Value, u32)>,
}

pub struct TranslateOut {
    pub atoms: translate::AtomTable,
    pub source_id_to_func: HashMap<u32, Func>,
    /// Per sid, the function actually sitting in the funcref table: the
    /// body itself (single-result ABI) or its `night_abi_sig` adapter
    /// (widened-ABI bodies).
    pub source_id_to_table_func: HashMap<u32, Func>,
    pub sid_to_index: HashMap<u32, u32>,
    pub counter_patches: Vec<(Func, waffle::Value, u32)>,
    pub descriptor_patches: Vec<(Func, waffle::Value, u32)>,
    /// The scripts' bodies. The caller finishes them after its last patch.
    pub encoded: encode::Encoded,
    pub regex_entries: Vec<(JsString, u32, u32, u32, u32, u32)>,
    pub prop_ic_base: usize,
    pub prop_ic_size: usize,
    pub call_cells_base: usize,
    pub call_cells_size: usize,
    pub alloc_cells_base: usize,
    pub alloc_cells_size: usize,
    pub intrinsic_cells_base: usize,
    pub intrinsic_cells_size: usize,
    /// What a generic construct allocates for each constructor, by its
    /// funcref-table index (u32 each, 0 = unknown). The production caller fills
    /// in `ctor_allocs`. In-process batches leave it zero.
    pub ctor_nslots_base: usize,
    pub ctor_nslots_size: usize,
    /// Constructor with a layout -> the class word of a new object, with the
    /// number of fixed slots in its low 16 bits.
    pub ctor_allocs: HashMap<ScriptId, u32>,
}

/// How many functions `translate_all` adds before those of the scripts.
pub(crate) const SHARED_FUNCTIONS: u32 = 11;

/// The names of the functions that have one, by script.
pub fn function_names(source: &Source) -> HashMap<u32, String> {
    let mut names: HashMap<u32, String> = source
        .objects
        .iter()
        .filter_map(|o| match o {
            SourceObject::Object(od) => {
                let s = od.script?;
                match source.object(od.name?) {
                    SourceObject::String(n) => Some((s.id(), String::from_utf16_lossy(n.chars()))),
                    _ => None,
                }
            }
            _ => None,
        })
        .collect();
    // Self-hosted scripts have no named function object in the tree;
    // name them by their global path (marked, to tell them apart).
    for (id, path) in &source.selfhosted {
        names.entry(id.id()).or_insert_with(|| format!("[self-hosted] {path}"));
    }
    names
}

/// Translate one script with the tiers `opts.pipeline` allows, in order,
/// and report which one took it (`docs/BASELINE.md` §5).
fn translate_for_pipeline(
    ctx: &translate::TranslateCtx,
    m: &mut Module,
    atoms: &mut translate::AtomTable,
    sid: ScriptId,
    script: &crate::bytecode::Script,
    is_global: bool,
    mir_pre: Option<mir::Prebuilt>,
    resumes: &BTreeMap<ScriptId, ResumeNumbers>,
) -> Result<(translate::Outcome, tier::TierStatus), String> {
    use crate::options::Pipeline;
    use tier::{Decline, Tier, TierStatus};
    let mut declines = vec![];
    let (first, outcome) = match ctx.opts.pipeline {
        Pipeline::Mir => match mir::translate_script(
            ctx,
            m,
            atoms,
            sid,
            script,
            is_global,
            mir_pre.expect("a MIR script is prebuilt"),
            resumes,
        )? {
            Ok(outcome) => (Tier::Mir, outcome),
            Err(reason) => {
                declines.push(Decline::new(Tier::Mir, reason));
                let resumes = resumes.get(&sid).map_or(&[][..], |r| r.words());
                (
                    Tier::Baseline,
                    baseline::translate_script(ctx, m, atoms, sid, script, is_global, resumes)?,
                )
            }
        },
        Pipeline::Baseline => (
            Tier::Baseline,
            baseline::translate_script(ctx, m, atoms, sid, script, is_global, &[])?,
        ),
    };
    let tier = match &outcome {
        translate::Outcome::Compiled { .. } => first,
        translate::Outcome::Skipped(reason) => {
            declines.push(Decline {
                allowed: first == Tier::Baseline && reason == baseline::FORCE_INTERPRETER,
                ..Decline::new(first, reason.clone())
            });
            Tier::Interp
        }
    };
    Ok((outcome, TierStatus { tier, declines }))
}

/// Translate every compilable script (and regex program) into an appended
/// body, then arm the likely-callee / fuse-call sites and patch the cell-region
/// placeholder consts. `skip` and `on_compiled` are the caller's per-script
/// hooks (debug skip lists, compiled-script bookkeeping; a caller can pass
/// no-ops). `post_region` supplies the base of the contiguous
/// post-translation region (prop-IC ways + cell regions), given its total
/// size, that of the profile's counters and that of the descriptors. Snapshots use the
/// fixed `env.prop_ic_base`. In-process, the caller allocates it with space for the
/// counters (after an 8-aligned pad) and the descriptors behind it.
pub fn translate_all(
    m: &mut Module,
    source: &Source,
    root_id: SourceObjectId,
    opts: &Options,
    mut helpers: translate::Helpers,
    env: &EnvLayout,
    // The compilation's string table, moved in for the translation phase
    // (`std::mem::take(&mut env.facts.names)` at the call site): codegen
    // still interns -- it reaches scripts the analysis skipped -- and the
    // atom table adds the emitted module's dense `atomId` numbering on top of
    // the shared ids.
    names: Names,
    mem: waffle::Memory,
    skip: &mut dyn FnMut(SourceObjectId) -> bool,
    on_compiled: &mut dyn FnMut(SourceObjectId, u32),
    post_region: &mut dyn FnMut(u32, u32, u32) -> Result<u32, String>,
) -> Result<TranslateOut, String> {
    let mut atoms = translate::AtomTable::new(names);
    helpers.prop_set = mir::outline::build_prop_set(m, &helpers);
    let (prop_get_pure, prop_get_pure_body, ic_region) = translate::build_prop_get_pure(m, &helpers);
    helpers.prop_get_pure = prop_get_pure;
    let shared_call = mir::outline::build_call(m, &helpers);
    helpers.shared_call = shared_call.func;
    helpers.shared_new_object = mir::outline::build_new_literal(m, &helpers, source.host, false);
    helpers.shared_new_array = mir::outline::build_new_literal(m, &helpers, source.host, true);
    helpers.shared_new_lambda = mir::outline::build_new_lambda(m, &helpers, source.host);
    helpers.shared_block_env = [mir::outline::BlockEnv::Push, mir::outline::BlockEnv::Freshen, mir::outline::BlockEnv::Recreate]
        .map(|kind| mir::outline::build_block_env(m, &helpers, source.host, kind));
    helpers.accessor_probe = mir::outline::build_accessor_probe(m, &helpers);
    helpers.lit_init = mir::outline::build_lit_init(m, &helpers);
    let shared: [Func; SHARED_FUNCTIONS as usize] = [
        helpers.prop_set,
        helpers.prop_get_pure,
        helpers.shared_call,
        helpers.shared_new_object,
        helpers.shared_new_array,
        helpers.shared_new_lambda,
        helpers.shared_block_env[0],
        helpers.shared_block_env[1],
        helpers.shared_block_env[2],
        helpers.accessor_probe,
        helpers.lit_init,
    ];
    for f in shared {
        place_in_table(m, f)?;
    }

    // Direct calls: callee source_id -> its compiled `Func` (for the direct
    // `call` target), and the collected per-function placeholders to rewrite once
    // all bodies are placed.
    let mut source_id_to_func: HashMap<u32, Func> = HashMap::default();
    let mut source_id_to_table_func: HashMap<u32, Func> = HashMap::default();
    let mut sid_to_index: HashMap<u32, u32> = HashMap::default();
    let mut pending_adapters: Vec<(SourceObjectId, Func)> = Vec::new();
    let mut body_off_patch_sites: Vec<(Func, waffle::Value)> = Vec::new();
    #[allow(clippy::type_complexity)]
    let mut pending_extras: Vec<(
        SourceObjectId,
        Func,
        Vec<PendingExtra>,
        Vec<(waffle::Value, usize)>,
    )> = Vec::new();
    let mut encoded = encode::Encoded::default();
    let mut ctor_nslots_patch_sites: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut likely_patches: Vec<(Func, waffle::Value, waffle::Value, u32)> = Vec::new();
    let mut call_cell_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mir::outline::SharedCall { func, body, body_off, trash_cell } = shared_call;
    encoded.insert(func, encode::encode(body, &[body_off, trash_cell])?);
    body_off_patch_sites.push((func, body_off));
    call_cell_patches.push((func, trash_cell, 0));
    let mut intrinsic_cell_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut alloc_cell_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut iof_cell_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut construct_cell_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut counter_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut descriptor_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    let mut prop_ic_patches: Vec<(Func, waffle::Value, u32)> = Vec::new();
    encoded.insert(prop_get_pure, encode::encode(prop_get_pure_body, &[ic_region])?);
    prop_ic_patches.push((prop_get_pure, ic_region, 0));
    let mut n_compiled = 0usize;
    let mut n_skipped = 0usize;
    let script_ids: Vec<SourceObjectId> = source
        .objects()
        .filter_map(|(id, obj)| matches!(obj, SourceObject::Script(_)).then_some(id))
        .collect();
    let script_of = |id: SourceObjectId| match source.object(id) {
        SourceObject::Script(script) => script,
        _ => unreachable!(),
    };
    let known = crate::profile::Known::new(
        source,
        opts,
        script_ids.iter().map(|&id| (ScriptId::new(id.id()), script_of(id))),
    )?;
    let tx_ctx = translate::TranslateCtx {
        helpers,
        source,
        opts,
        syn_gnames: &env.syn_gnames,
        lexical_gnames: &env.lexical_gnames,
        path_roots: &env.path_roots,
        binding_preds: &env.binding_preds,
        facts: &env.facts,
        this_layouts_in: &env.this_layouts_tx,
        stamp_ctors_in: &env.stamp_ctors_tx,
        layout_addpred_in: &env.layout_addpred_tx,
        ctor_nslots_in: &env.ctor_nslots_tx,
        deleg_restamps_in: &env.deleg_restamps_tx,
        arg_restamps_in: &env.arg_restamps_tx,
        local_restamps_in: &env.local_restamps_tx,
        restamp_keys_in: &env.restamp_keys_tx,
        construct_sites_in: &env.construct_sites_tx,
        lit_stamps_in: &env.lit_stamps_tx,
        lit_nslots_in: &env.lit_nslots_tx,
        prop_sites_in: &env.prop_sites_tx,
        method_sites_in: &env.method_sites_tx,
        path_sites_in: &env.path_sites_tx,
        closed_layouts_in: &env.closed_layouts_tx,
        layout_field_types_in: &env.layout_field_types_tx,
        fused_gnames: &env.fused_gnames_tx,
        known: &known,
    };
    let ctor_allocs = mir::stamp::ctor_allocs(&tx_ctx);
    let mut tier_census = tier::TierCensus::default();
    // `--dump-tiers`: each script's function name, for reading censuses.
    let fn_names: HashMap<u32, String> =
        if opts.diagnostics.tiers || opts.diagnostics.viz.is_some() { function_names(source) } else { HashMap::default() };
    let mut work = Vec::with_capacity(script_ids.len());
    for id in script_ids {
        if skip(id) || (id != root_id && known.interpreted(ScriptId::new(id.id()))) {
            n_skipped += 1;
        } else {
            work.push(id);
        }
    }
    // MIR's front half (build, optimize, verify) reads only the analysis,
    // so it runs in parallel a chunk at a time, ahead of the serial loop
    // that lowers into the module and grows the atom table. It reads the
    // analysis-time names, never the table codegen interns into. A chunk
    // bounds how many built functions are held at once.
    let mir_names = (opts.pipeline == crate::options::Pipeline::Mir).then(|| atoms.names.clone());
    const MIR_CHUNK: usize = 256;
    let mut viz_records: Vec<String> = vec![];
    let mut tally = mir::policy::Tally::default();
    let mut heats = mir::policy::Heats::new(work.iter().map(|&id| (ScriptId::new(id.id()), script_of(id))), tx_ctx.facts, ScriptId::new(root_id.id()));
    heats.add_often(work.iter().map(|&id| ScriptId::new(id.id())).filter(|&sid| known.ran_often(sid)));
    let cutoff = match &mir_names {
        Some(names) => {
            let scripts: Vec<_> =
                work.iter()
                    .filter(|&&id| id != root_id)
                    .map(|&id| (ScriptId::new(id.id()), script_of(id)))
                    .filter(|&(sid, _)| !known.never_ran(sid))
                    .collect();
            mir::policy::Cutoff::of_program(&tx_ctx, names, opts, &scripts, &heats)
        }
        None => mir::policy::Cutoff(0),
    };
    // The resumes that each script's baseline body gets from its MIR body and
    // from the exits of its inlined copies, in the chunks so far.
    let mut resumes: BTreeMap<ScriptId, ResumeNumbers> = BTreeMap::new();
    let mut inline_targets: Vec<InlineTarget> = vec![];
    for chunk in work.chunks(MIR_CHUNK) {
        let mut prebuilt: Vec<Option<mir::Prebuilt>> = match &mir_names {
            Some(names) => chunk
                .par_iter()
                .map(|&id| {
                    let sid = ScriptId::new(id.id());
                    Some(mir::prebuild(&tx_ctx, names, sid, script_of(id), id == root_id, cutoff, heats.get(sid)))
                })
                .collect(),
            None => chunk.iter().map(|_| None).collect(),
        };
        for (id, pre) in chunk.iter().zip(&prebuilt) {
            for &w in pre.iter().flat_map(|p| &p.resumes) {
                resumes.entry(ScriptId::new(id.id())).or_default().add(w);
            }
        }
        for &(sid, w) in prebuilt.iter().flatten().flat_map(|p| &p.inline_resumes) {
            resumes.entry(sid).or_default().add(w);
        }
        // The chunk's bodies, with the values to patch, and those of its
        // scripts' extra bodies. Encoded in parallel once it is translated.
        let mut bodies: Vec<(Func, waffle::FunctionBody, Vec<waffle::Value>)> = vec![];
        let mut extras: Vec<(waffle::FunctionBody, Vec<waffle::Value>)> = vec![];
        let first_pending = pending_extras.len();
        for (&id, pre) in chunk.iter().zip(prebuilt.drain(..)) {
            let script = script_of(id);
            let sid = ScriptId::new(id.id());
            if let Some(pre) = &pre {
                tally.add(pre.verdict, pre.saved);
            }
            let (outcome, status) =
                translate_for_pipeline(&tx_ctx, m, &mut atoms, sid, script, id == root_id, pre, &resumes)?;
            if let Some(n) = fn_names.get(&id.id()) {
                if opts.diagnostics.tiers {
                    crate::diag_line!("night: script sid#{sid} {n}");
                }
            }
            if opts.diagnostics.viz.is_some() {
                let texts = mir::VIZ_TEXTS.lock().unwrap().remove(&sid.get());
                viz_records.push(viz::record(
                    source,
                    id.id(),
                    script,
                    fn_names.get(&id.id()).map(String::as_str),
                    &format!("{status}"),
                    texts.as_ref(),
                ));
            }
            tier_census.record(sid, status, opts.diagnostics.tiers);
            match outcome {
                translate::Outcome::Compiled {
                    sig,
                    body,
                    likely_patches: lp,
                    call_cell_patches: ccp,
                    alloc_cell_patches: acp,
                    iof_cell_patches: icp,
                    construct_cell_patches: xcp,
                    counter_patches: ctp,
                    descriptor_patches: dsp,
                    intrinsic_cell_patches: gicp,
                    prop_ic_patches: icp2,
                    body_off_patches: bop,
                    ctor_nslots_patches: cnp,
                    extra_bodies,
                    extra_call_patches,
                } => {
                    if opts.diagnostics.stats {
                        let (mut calls, mut stores) = (0, 0);
                        for (_, d) in body.values.entries() {
                            match d {
                                waffle::ValueDef::Operator(
                                    waffle::Operator::Call { .. } | waffle::Operator::CallIndirect { .. },
                                    ..,
                                ) => calls += 1,
                                waffle::ValueDef::Operator(waffle::Operator::I64Store { .. }, ..) => stores += 1,
                                _ => {}
                            }
                        }
                        crate::diag_line!(
                            "night: body sid#{} blocks {} values {} calls {calls} i64stores {stores}",
                            id.id(),
                            body.blocks.len(),
                            body.values.len()
                        );
                    }
                    let f = m.funcs.push(FuncDecl::Compiled(sig, format!("night_script_{}", id.id()), vec![]));
                    let mut patched: Vec<waffle::Value> = lp.iter().flat_map(|&(e, c, _)| [e, c]).collect();
                    for patches in [&ccp, &acp, &icp, &xcp, &ctp, &dsp, &gicp, &icp2] {
                        patched.extend(patches.iter().map(|&(v, _)| v));
                    }
                    patched.extend(bop.iter().chain(&cnp).copied());
                    patched.extend(extra_call_patches.iter().map(|&(v, _)| v));
                    bodies.push((f, body, patched));
                    // Widened-ABI bodies (MIR, baseline) go in the table behind a
                    // `night_abi_sig` adapter; direct-call patches still
                    // target the body itself (source_id_to_func). The body
                    // takes its own table slot now (the module's table order
                    // must stay exactly the blob order -- the in-process
                    // runner appends every blob to the funcref table) and the
                    // adapters are emitted as one contiguous block after the
                    // loop, because interleaving them with bodies measurably
                    // worsens instruction-cache behaviour. `body slot ==
                    // adapter slot - count`
                    // holds because bodies and adapters keep the same order.
                    if sig == tx_ctx.helpers.night_abi_sig2 {
                        place_in_table(m, f)?;
                        pending_adapters.push((id, f));
                    } else {
                        let index = place_in_table(m, f)?;
                        on_compiled(id, index);
                        source_id_to_table_func.insert(id.id(), f);
                        sid_to_index.insert(id.id(), index);
                    }
                    source_id_to_func.insert(id.id(), f);
                    if opts.diagnostics.stats {
                        crate::diag_line!("night: body sid#{} func {}", id.id(), waffle::entity::EntityRef::index(f));
                    }
                    for (expected, call, callee_sid) in lp {
                        likely_patches.push((f, expected, call, callee_sid));
                    }
                    for (addr, idx) in ccp {
                        call_cell_patches.push((f, addr, idx));
                    }
                    for (addr, idx) in acp {
                        alloc_cell_patches.push((f, addr, idx));
                    }
                    for (addr, idx) in icp {
                        iof_cell_patches.push((f, addr, idx));
                    }
                    for (addr, idx) in xcp {
                        construct_cell_patches.push((f, addr, idx));
                    }
                    for (addr, idx) in ctp {
                        counter_patches.push((f, addr, idx));
                    }
                    for (addr, off) in dsp {
                        descriptor_patches.push((f, addr, off));
                    }
                    for (addr, row) in gicp {
                        intrinsic_cell_patches.push((f, addr, row));
                    }
                    for (addr, off) in icp2 {
                        prop_ic_patches.push((f, addr, off));
                    }
                    for v in bop {
                        body_off_patch_sites.push((f, v));
                    }
                    for v in cnp {
                        ctor_nslots_patch_sites.push((f, v, 0));
                    }
                    if mir::inline_eligible(&tx_ctx, sid, script) {
                        let (body, onramps) = match extra_bodies.first() {
                            Some(x) => (BaselineBody::Extra(pending_extras.len()), x.onramps.clone()),
                            None => (BaselineBody::Main(f), vec![]),
                        };
                        let resumes = resumes.get(&sid).map_or(0, |r| r.words().len());
                        inline_targets.push(InlineTarget { id, body, resumes, onramps });
                    }
                    if !extra_bodies.is_empty() {
                        let pending = extra_bodies
                            .into_iter()
                            .map(|x| {
                                let mut patched = x.body_off_patches.clone();
                                patched.extend(&x.main_call_patches);
                                patched.extend(x.prop_ic_patches.iter().map(|&(v, _)| v));
                                extras.push((x.body, patched));
                                PendingExtra {
                                    sig: x.sig,
                                    body: None,
                                    body_off_patches: x.body_off_patches,
                                    main_call_patches: x.main_call_patches,
                                    prop_ic_patches: x.prop_ic_patches,
                                }
                            })
                            .collect();
                        pending_extras.push((id, f, pending, extra_call_patches));
                    }
                    n_compiled += 1;
                }
                translate::Outcome::Skipped(reason) => {
                    n_skipped += 1;
                    log::trace!("night: skip script#{} ({reason})", id.id());
                }
            }
        }
        let done: Result<Vec<_>, String> =
            bodies.into_par_iter().map(|(f, body, patched)| Ok((f, encode::encode(body, &patched)?))).collect();
        for (f, body) in done? {
            encoded.insert(f, body);
        }
        let done: Result<Vec<_>, String> =
            extras.into_par_iter().map(|(body, patched)| encode::encode(body, &patched)).collect();
        for (x, body) in pending_extras[first_pending..].iter_mut().flat_map(|p| &mut p.2).zip(done?) {
            x.body = Some(body);
        }
    }
    // A caller in a later chunk may exit from an inlined copy at a pc that
    // the script's baseline body doesn't resume at. Build such a body again.
    let mut rebuilt = vec![];
    for t in inline_targets {
        let sid = ScriptId::new(t.id.id());
        let resumes = resumes.get(&sid).map_or(&[][..], |r| r.words());
        if resumes.len() == t.resumes {
            continue;
        }
        if opts.diagnostics.stats {
            crate::diag_line!("night: baseline body sid#{sid} built again for resumes {:?}", &resumes[t.resumes..]);
        }
        let script = script_of(t.id);
        let built =
            baseline::build_body(&tx_ctx, m, &mut atoms, sid, script, t.id == root_id, resumes, &t.onramps)?
                .map_err(|e| format!("BUG: sid#{sid}'s baseline body declined with more resumes ({e})"))?;
        rebuilt.push((t.body, built));
    }
    let rebuilt: Result<Vec<_>, String> = rebuilt
        .into_par_iter()
        .map(|(place, b)| {
            let mut patched = b.body_off_patches.clone();
            patched.extend(&b.main_calls);
            patched.extend(b.prop_ic_patches.iter().map(|&(v, _)| v));
            let extra = PendingExtra {
                sig: b.sig,
                body: Some(encode::encode(b.body, &patched)?),
                body_off_patches: b.body_off_patches,
                main_call_patches: b.main_calls,
                prop_ic_patches: b.prop_ic_patches,
            };
            Ok((place, extra))
        })
        .collect();
    let mut replaced: HashMap<Func, PendingExtra> = HashMap::default();
    for (place, x) in rebuilt? {
        match place {
            BaselineBody::Extra(i) => pending_extras[i].2 = vec![x],
            BaselineBody::Main(f) => {
                replaced.insert(f, x);
            }
        }
    }
    if !replaced.is_empty() {
        body_off_patch_sites.retain(|(f, _)| !replaced.contains_key(f));
        prop_ic_patches.retain(|(f, ..)| !replaced.contains_key(f));
        for (f, x) in replaced {
            encoded.insert(f, x.body.unwrap());
            body_off_patch_sites.extend(x.body_off_patches.into_iter().map(|v| (f, v)));
            prop_ic_patches.extend(x.prop_ic_patches.into_iter().map(|(v, off)| (f, v, off)));
        }
    }
    if let Some(path) = &opts.diagnostics.viz {
        viz_records.extend(viz::layouts_record());
        let mut text = viz_records.join("\n");
        text.push('\n');
        std::fs::write(path, text).map_err(|e| format!("writing {path}: {e}"))?;
    }
    // The contiguous adapter block (see the loop comment): one
    // `night_abi_sig` adapter per widened-ABI body, in body order, so every
    // body's table slot is exactly `its adapter's slot - n_bodies`. The
    // `funcidx - offset` placeholders patch to that count.
    let n_bodies = u32::try_from(pending_adapters.len()).unwrap();
    for &(id, f) in &pending_adapters {
        let a = abi_adapter(m, tx_ctx.helpers.night_abi_sig, f, id.id());
        let index = place_in_table(m, a)?;
        on_compiled(id, index);
        source_id_to_table_func.insert(id.id(), a);
        sid_to_index.insert(id.id(), index);
    }
    // Extra bodies (a MIR script's baseline body) after the adapter block,
    // so the body/adapter offset above still holds; then point the direct
    // calls between a script's bodies at their functions.
    for (id, main, extras, calls) in pending_extras {
        let mut funcs = vec![];
        for (i, x) in extras.into_iter().enumerate() {
            let f = m.funcs.push(FuncDecl::Compiled(x.sig, format!("night_script_{}_{i}", id.id()), vec![]));
            encoded.insert(f, x.body.unwrap());
            for v in x.main_call_patches {
                encoded.set_call(f, v, main);
            }
            place_in_table(m, f)?;
            for v in x.body_off_patches {
                body_off_patch_sites.push((f, v));
            }
            for (addr, off) in x.prop_ic_patches {
                prop_ic_patches.push((f, addr, off));
            }
            funcs.push(f);
        }
        for (v, i) in calls {
            encoded.set_call(main, v, funcs[i]);
        }
    }
    for (f, v) in body_off_patch_sites {
        encoded.set_const(f, v, n_bodies);
    }
    if opts.diagnostics.stats {
        crate::diag_line!("night: {n_compiled} scripts compiled, {n_skipped} skipped");
        if mir_names.is_some() {
            crate::diag_line!("{}", tally.summary(cutoff));
            if let Some(line) = known.summary() {
                crate::diag_line!("{line}");
            }
        }
    }
    if opts.diagnostics.tiers {
        crate::diag_line!("{}", tier_census.summary());
    }
    if opts.strict_coverage {
        tier_census.check_strict()?;
    }

    // ---- Regex AOT: compile each snapshotted irregexp bytecode program to a
    // wasm matcher (one per subject encoding) with its own all-i32 signature
    // (callable from C by casting the table index to a function pointer).
    // Entries land in the regex descriptor table the reactor parses at
    // startup; a variant that fails to translate keeps table index 0 (the
    // runtime falls back to the bytecode interpreter for it).
    let regex_sig = m.signatures.push(SignatureData {
        params: vec![
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
            Type::I32,
        ],
        returns: vec![Type::I32],
    });
    let regex_ci_helper = find_export_func(m, "night_runtime_regex_ci_compare").ok();
    // (pattern, flags, latin1 idx, twobyte idx, num_registers, pair_count)
    let mut regex_entries: Vec<(JsString, u32, u32, u32, u32, u32)> = Vec::new();
    {
        let mut n_regex_variants = 0usize;
        for (i, rp) in source.regex_programs.iter().enumerate() {
            let mut idx_pair = [0u32; 2];
            for (k, (bytes, wide)) in [(&rp.latin1_bytecode, false), (&rp.twobyte_bytecode, true)]
                .iter()
                .enumerate()
            {
                let body = if !rp.atom.is_empty() {
                    regex::translate_atom(m, regex_sig, mem, &rp.atom, *wide)
                } else if !bytes.is_empty() {
                    let inp = regex::RegexTranslateInput {
                        bytecode: bytes,
                        wide: *wide,
                        total_regs: rp.num_registers,
                        output_regs: rp.pair_count * 2,
                    };
                    regex::translate(m, regex_sig, mem, regex_ci_helper, &inp)
                } else {
                    continue;
                };
                match body {
                    Ok(body) => {
                        let f = m.funcs.push(FuncDecl::Body(
                            regex_sig,
                            format!("night_regex_{}_{}", i, if *wide { "tb" } else { "l1" }),
                            body,
                        ));
                        idx_pair[k] = place_in_table(m, f)?;
                        n_regex_variants += 1;
                    }
                    Err(e) => {
                        log::warn!(
                            "night: regex#{i} {} variant skipped: {e}",
                            if *wide { "twobyte" } else { "latin1" }
                        );
                    }
                }
            }
            if idx_pair[0] != 0 || idx_pair[1] != 0 {
                regex_entries.push((
                    rp.pattern.clone(),
                    rp.flags,
                    idx_pair[0],
                    idx_pair[1],
                    rp.num_registers,
                    rp.pair_count,
                ));
            }
        }
        if opts.diagnostics.stats {
            crate::diag_line!(
                "night: {} regexes AOT-compiled ({} matcher variants) of {}",
                regex_entries.len(),
                n_regex_variants,
                source.regex_programs.len()
            );
        }
    }

    // Likely-callee sites: patch the expected-funcidx const to the callee's
    // table index and the stub `call` to the callee body. An uncompiled
    // callee leaves the const at u32::MAX (never equals a live funcidx), so
    // the likely arm is dead and dispatch stays classify + call_indirect.
    let mut n_likely = 0usize;
    for (f, expected, call, callee_sid) in likely_patches {
        let (Some(&callee), Some(&index)) = (
            source_id_to_func.get(&callee_sid),
            sid_to_index.get(&callee_sid),
        ) else {
            continue;
        };
        encoded.set_const(f, expected, index);
        encoded.set_call(f, call, callee);
        n_likely += 1;
    }
    if opts.diagnostics.stats {
        crate::diag_line!("night: {n_likely} likely-callee sites armed");
    }

    let prop_ic_size = atoms.prop_cache_count() as usize * translate::INLINE_IC_STRIDE as usize;
    if opts.diagnostics.stats {
        crate::diag_line!(
            "night: {} property-IC sites, {} bytes ({} per site)",
            atoms.prop_cache_count(),
            prop_ic_size,
            translate::INLINE_IC_STRIDE
        );
    }
    let call_cells_size = if atoms.call_cell_count() > 0 {
        (atoms.call_cell_count() as usize + 1) * translate::CALL_CELL_BYTES as usize
    } else {
        0
    };
    let alloc_cells_size = atoms.alloc_cell_count() as usize * translate::ALLOC_CELL_BYTES as usize;
    let iof_cells_size = if atoms.iof_cell_count() > 0 {
        (atoms.iof_cell_count() as usize + 1) * translate::IOF_CELL_BYTES as usize
    } else {
        0
    };
    let construct_cells_size = if atoms.construct_cell_count() > 0 {
        (atoms.construct_cell_count() as usize + 1) * translate::CONSTRUCT_CELL_BYTES as usize
    } else {
        0
    };
    let intrinsic_cells_size =
        atoms.intrinsic_cell_count() as usize * translate::INTRINSIC_CELL_BYTES as usize;
    // Ctor-nslots region: one u32 per funcref-table index, absolute
    // indexing (the classified funcidx indexes it directly; the prefix
    // below the first script slot stays zero). Static data -- deliberately
    // absent from every GC-zeroing descriptor.
    let ctor_nslots_size = 4 * (sid_to_index.values().max().copied().unwrap_or(0) as usize + 1);
    let post_total = prop_ic_size
        + call_cells_size
        + alloc_cells_size
        + iof_cells_size
        + construct_cells_size
        + intrinsic_cells_size
        + ctor_nslots_size;
    let prop_ic_base = post_region(
        u32::try_from(post_total).map_err(|_| "post-translation region exceeds u32".to_string())?,
        u32::try_from(atoms.counters_size()).map_err(|_| "counters exceed u32".to_string())?,
        u32::try_from(atoms.descriptor_bytes().len()).map_err(|_| "descriptors exceed u32".to_string())?,
    )? as usize;
    // Prop-IC way/row consts were emitted with the layout base already baked
    // (a no-op re-patch there); re-anchor them to the served region base.
    // A relative patch (MIR's, `abi::IC_PATCH_RELATIVE`) is the site's
    // offset from the base its function loads from the context.
    let (rel, abs): (Vec<_>, Vec<_>) = prop_ic_patches
        .into_iter()
        .partition(|&(_, _, off)| off & crate::wasm::mir::abi::IC_PATCH_RELATIVE != 0);
    let rel = rel
        .into_iter()
        .map(|(f, v, off)| (f, v, off & !crate::wasm::mir::abi::IC_PATCH_RELATIVE))
        .collect();
    patch_const(&mut encoded, rel, 0, 1);
    patch_const(&mut encoded, abs, u32::try_from(prop_ic_base).unwrap(), 1);
    // Callee value-cell region: one 16-byte row per inline-classify site (plus
    // the shared trash row 0 nursery-callee stores divert to), right after the
    // prop-IC ways. Its base is only known now (the prop-IC size is a
    // translation output), so each site baked placeholder address consts;
    // patch them to the real row addresses. No data segment: zero == empty
    // row. The reactor zeroes the region on major GC (cached value/script
    // bits are GC pointers).
    let call_cells_base = prop_ic_base + prop_ic_size;
    patch_const(
        &mut encoded,
        call_cell_patches,
        u32::try_from(call_cells_base).unwrap(),
        translate::CALL_CELL_BYTES,
    );
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} callee value cells", atoms.call_cell_count());
    }
    // Inline-alloc cell region: one 32-byte row per object/array literal
    // site, right after the call cells (same lifecycle: placeholder consts
    // patched here, no data segment so zero == empty, reactor zeroes on
    // major GC since rows cache shape/site pointers).
    let alloc_cells_base = call_cells_base + call_cells_size;
    patch_const(
        &mut encoded,
        alloc_cell_patches,
        u32::try_from(alloc_cells_base).unwrap(),
        translate::ALLOC_CELL_BYTES,
    );
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} inline-alloc cells", atoms.alloc_cell_count());
    }
    // Instanceof cell region: one 16-byte row per Instanceof site (row idx+1,
    // row 0 reserved), right after the alloc cells. No data segment (zero ==
    // empty). NOT GC-zeroed -- the per-cell generation stamp (populated with
    // InlineGen(), which the major-GC callback bumps) invalidates stale rows,
    // and the inline hit reads the live prototype off the receiver, never a
    // cached pointer.
    let iof_cells_base = alloc_cells_base + alloc_cells_size;
    patch_const(
        &mut encoded,
        iof_cell_patches,
        u32::try_from(iof_cells_base).unwrap(),
        translate::IOF_CELL_BYTES,
    );
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} instanceof cells", atoms.iof_cell_count());
    }
    // Construct-`this` cell region: one 40-byte row per specialized `new` site
    // (row idx+1), right after the iof cells. No data segment (zero == empty).
    // NOT GC-zeroed -- the generation stamp invalidates stale rows and the
    // inline hit re-reads the live ctor prototype; the nursery-bump alloc
    // fields are only consulted after those guards pass.
    let construct_cells_base = iof_cells_base + iof_cells_size;
    patch_const(
        &mut encoded,
        construct_cell_patches,
        u32::try_from(construct_cells_base).unwrap(),
        translate::CONSTRUCT_CELL_BYTES,
    );
    if opts.diagnostics.stats {
        crate::diag_line!("night: {} construct cells", atoms.construct_cell_count());
    }
    // Intrinsic value-cell region: one 8-byte row per distinct intrinsic name
    // (shared across sites), right after the construct cells. No data segment
    // (zero == unresolved); the reactor zeroes it on major GC (cached bits
    // are GC pointers).
    let intrinsic_cells_base = construct_cells_base + construct_cells_size;
    patch_const(
        &mut encoded,
        intrinsic_cell_patches,
        u32::try_from(intrinsic_cells_base).unwrap(),
        translate::INTRINSIC_CELL_BYTES,
    );
    if opts.diagnostics.stats {
        crate::diag_line!(
            "night: {} intrinsic value cells",
            atoms.intrinsic_cell_count()
        );
    }
    let ctor_nslots_base = intrinsic_cells_base + intrinsic_cells_size;
    patch_const(
        &mut encoded,
        ctor_nslots_patch_sites,
        u32::try_from(ctor_nslots_base).unwrap(),
        1,
    );

    Ok(TranslateOut {
        atoms,
        source_id_to_func,
        source_id_to_table_func,
        sid_to_index,
        counter_patches,
        descriptor_patches,
        encoded,
        regex_entries,
        prop_ic_base,
        prop_ic_size,
        call_cells_base,
        call_cells_size,
        alloc_cells_base,
        alloc_cells_size,
        intrinsic_cells_base,
        intrinsic_cells_size,
        ctor_nslots_base,
        ctor_nslots_size,
        ctor_allocs,
    })
}

/// End `block` with a branch on `cond`. If `cond` combines two comparisons,
/// each gets a branch, because Cranelift materializes the results of both to
/// combine them.
pub(crate) fn branch_on(
    body: &mut waffle::FunctionBody,
    block: waffle::Block,
    cond: waffle::Value,
    if_true: waffle::BlockTarget,
    if_false: waffle::BlockTarget,
) {
    if let ValueDef::Operator(op, args, _) = body.values[cond] {
        match (op, &body.arg_pool[args]) {
            (Operator::I32And | Operator::I32Or, &[a, b]) if is_comparison(body, a) && is_comparison(body, b) => {
                let next = body.add_block();
                let to_next = waffle::BlockTarget { block: next, args: vec![] };
                if op == Operator::I32And {
                    branch_on(body, block, a, to_next, if_false.clone());
                } else {
                    branch_on(body, block, a, if_true.clone(), to_next);
                }
                return branch_on(body, next, b, if_true, if_false);
            }
            (Operator::I32Eqz, &[a]) if is_comparison(body, a) => {
                return branch_on(body, block, a, if_false, if_true);
            }
            _ => {}
        }
    }
    body.set_terminator(block, waffle::Terminator::CondBr { cond, if_true, if_false });
}

/// Whether `v` is the result of a comparison or combines such results.
fn is_comparison(body: &waffle::FunctionBody, v: waffle::Value) -> bool {
    use Operator as O;
    let ValueDef::Operator(op, args, _) = body.values[v] else { return false };
    match op {
        O::I32And | O::I32Or => body.arg_pool[args].iter().all(|&a| is_comparison(body, a)),
        O::I32Eqz | O::I32Eq | O::I32Ne | O::I32LtS | O::I32LtU | O::I32GtS | O::I32GtU | O::I32LeS | O::I32LeU
        | O::I32GeS | O::I32GeU | O::I64Eqz | O::I64Eq | O::I64Ne | O::I64LtS | O::I64LtU | O::I64GtS | O::I64GtU
        | O::I64LeS | O::I64LeU | O::I64GeS | O::I64GeU | O::F64Eq | O::F64Ne | O::F64Lt | O::F64Gt | O::F64Le
        | O::F64Ge => true,
        _ => false,
    }
}

/// Remove the pure operations whose results aren't used.
pub(crate) fn remove_unused(body: &mut waffle::FunctionBody) {
    use waffle::entity::EntityRef;
    let mut uses = vec![0u32; body.values.len()];
    for (_, block) in body.blocks.entries() {
        for &v in &block.insts {
            body.values[v].visit_uses(&body.arg_pool, |u| uses[u.index()] += 1);
        }
        block.terminator.visit_uses(|u| uses[u.index()] += 1);
    }
    let blocks: Vec<waffle::Block> = body.blocks.iter().collect();
    for b in blocks {
        let mut insts = std::mem::take(&mut body.blocks[b].insts);
        // Backwards, because an operation can be the only use of an earlier one.
        let mut kept = insts.len();
        for i in (0..insts.len()).rev() {
            let v = insts[i];
            let pure = matches!(&body.values[v], ValueDef::Operator(op, ..) if op.is_pure());
            if pure && uses[v.index()] == 0 {
                body.values[v].visit_uses(&body.arg_pool, |u| uses[u.index()] -= 1);
            } else {
                kept -= 1;
                insts[kept] = v;
            }
        }
        insts.drain(..kept);
        body.blocks[b].insts = insts;
    }
}

/// Measurement aid (`NIGHT_PAD_SEED=s`): give `body` a never-taken entry
/// arm of a seed-dependent number of byte stores, so a build's functions
/// land at different addresses (code placement moves Octane scores by up
/// to 15% with byte-identical hot code). `argc` is param 2 of the shared
/// signature; no call passes the value tested.
pub(crate) fn pad_body(body: &mut waffle::FunctionBody, key: u64) {
    use waffle::entity::EntityRef;
    use waffle::{BlockTarget, MemoryArg, Terminator};
    let Some(seed) = std::env::var("NIGHT_PAD_SEED").ok().and_then(|s| s.parse::<u64>().ok()) else {
        return;
    };
    let mut h = seed ^ key.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= h >> 29;
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 32;
    let n = h % 97;
    let old = body.entry;
    let params: Vec<Type> = body.blocks[old].params.iter().map(|&(t, _)| t).collect();
    if n == 0 || params.len() < 3 || params[2] != Type::I32 {
        return;
    }
    let entry = body.add_block();
    let args: Vec<waffle::Value> = params.iter().map(|&t| body.add_blockparam(entry, t)).collect();
    let magic = body.add_op(entry, Operator::I32Const { value: 0x7fff_fff3 }, &[], &[Type::I32]);
    let cond = body.add_op(entry, Operator::I32Eq, &[args[2], magic], &[Type::I32]);
    let pad = body.add_block();
    for i in 0..n as u32 {
        let a = body.add_op(pad, Operator::I32Const { value: 16 + 8 * i }, &[], &[Type::I32]);
        let v = body.add_op(pad, Operator::I32Const { value: i }, &[], &[Type::I32]);
        let memory = MemoryArg { align: 0, offset: 0, memory: waffle::Memory::new(0) };
        body.add_op(pad, Operator::I32Store8 { memory }, &[a, v], &[]);
    }
    body.set_terminator(pad, Terminator::Br { target: BlockTarget { block: old, args: args.clone() } });
    body.set_terminator(
        entry,
        Terminator::CondBr {
            cond,
            if_true: BlockTarget { block: pad, args: vec![] },
            if_false: BlockTarget { block: old, args },
        },
    );
    body.entry = entry;
}
