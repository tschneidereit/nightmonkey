//! Module-level tables: what ops reference by id rather than carry inline
//! (MIR.md §1). The builder fills these from `LikelyFacts` and the
//! snapshot; after that, nothing downstream of the MIR reads the facts.

use std::collections::{BTreeMap, BTreeSet};

use crate::ids::{EnvSlot, JsString, LayoutKey, RegionRoot, ScriptId};
use crate::mir::entity::{AtomId, BindingId, EntityVec, FuseId, NativeId, RegionId, SnapObj};
use crate::mir::func::Func;
use crate::mir::types::{KeyRange, ObjKind, Type};
use crate::opsem::TaKind;

/// One predicted field of a layout: its name and the type its `TYPES`
/// bit guarantees (a `Val` type) when a load finds it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FieldDef {
    pub name: AtomId,
    pub claim: Type,
}

/// A predicted instance layout. Field `i` is fixed slot `i`; a `None`
/// is a slot the module does not describe (`hole` in the text format).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Layout {
    pub fields: Vec<Option<FieldDef>>,
    /// Typed fields with no slot prediction (`named` in the text format):
    /// a `TYPES` claim by name, whose accesses find the slot by IC.
    pub named: Vec<FieldDef>,
    /// For array layouts: the class region the stamp proves, which names
    /// the `Elements`/`ArrayLength` alias regions of its accesses.
    pub elements: Option<RegionRoot>,
    /// Whether its stamp may be CLOSED (`closed_layouts`): publishing an
    /// object of exactly its row then makes it so.
    pub closed: bool,
}

impl Layout {
    pub fn named_field(&self, name: AtomId) -> Option<&FieldDef> {
        self.named.iter().find(|f| f.name == name)
    }

    pub fn field(&self, name: AtomId) -> Option<(usize, &FieldDef)> {
        self.fields
            .iter()
            .enumerate()
            .find_map(|(i, f)| f.as_ref().filter(|f| f.name == name).map(|f| (i, f)))
    }
}

/// A snapshot object referenced by identity. Only its immutable
/// components are recorded: its layout is heap state, and a `const.obj`
/// type never claims it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SnapObjDef {
    pub kind: ObjKind,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct FuseDef {
    pub name: String,
    /// The fuse word's address (armed while it reads 1); 0 in a module
    /// with no runtime behind it.
    pub addr: u32,
}

/// A global binding, with the type its fast-path load may assume.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BindingDef {
    pub name: AtomId,
    pub claim: Type,
    /// The runtime's binding row (its syntactic global id, `syn_gnames`).
    pub slot: u32,
    /// Whether the binding is expected in the global lexical environment (a
    /// top-level `let`, `const` or `class`) instead of on the global object. A
    /// check fails if it isn't there.
    pub lexical: bool,
    /// The script whose function the analysis predicts the binding holds
    /// (`gname_fns`): `check.binding.fn` tests that it does, and a read
    /// under that check is the function, typed.
    pub pred: Option<ScriptId>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NativeDef {
    pub name: String,
}

/// An alias region (§6). `None` in a key/root position is the partial
/// wildcard (`Field(*, name)`, `Elements(*)`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Region {
    Field {
        name: AtomId,
        keys: Option<KeyRange>,
    },
    Elements(Option<RegionRoot>),
    ArrayLength(Option<RegionRoot>),
    TypedArrayData(TaKind),
    TypedArrayLength,
    Global(BindingId),
    Env(EnvSlot),
    /// The frame's current environment (its env slot). Only this frame's
    /// scope ops (`env.set`, `env.pop`) write it: code the frame calls
    /// runs in frames of its own, so `Unknown` does not cover it.
    FrameEnv,
    /// Every region.
    Unknown,
}

impl Region {
    /// May an access to `self` touch the same memory as one to `o`?
    pub fn overlaps(&self, o: &Region) -> bool {
        use Region::*;
        match (self, o) {
            (Unknown, FrameEnv) | (FrameEnv, Unknown) => false,
            (Unknown, _) | (_, Unknown) => true,
            (Field { name: a, keys: ka }, Field { name: b, keys: kb }) => {
                a == b
                    && match (ka, kb) {
                        (Some(x), Some(y)) => x.overlaps(y),
                        _ => true,
                    }
            }
            (Elements(a), Elements(b)) | (ArrayLength(a), ArrayLength(b)) => {
                a.is_none() || b.is_none() || a == b
            }
            // Views of different kinds can share a buffer.
            (TypedArrayData(_), TypedArrayData(_)) => true,
            (a, b) => a == b,
        }
    }
}

/// An atom that stands for a private name (`likelier::privates`): as a property
/// key, it is the symbol that the runtime has for it. An op may only name it
/// after `check.private` of the first name of its scope has passed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PrivateDef {
    /// The first name of the scope.
    pub leader: AtomId,
    /// The position among all private names of the compilation.
    pub index: u32,
    /// The address of the symbol, if it is known at compile time.
    pub symbol: Option<u32>,
}

/// The tables, plus the functions that reference them.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Module {
    pub atoms: EntityVec<AtomId, JsString>,
    pub privates: BTreeMap<AtomId, PrivateDef>,
    pub layouts: BTreeMap<LayoutKey, Layout>,
    pub snap_objs: EntityVec<SnapObj, SnapObjDef>,
    pub fuses: EntityVec<FuseId, FuseDef>,
    pub bindings: EntityVec<BindingId, BindingDef>,
    pub natives: EntityVec<NativeId, NativeDef>,
    pub regions: EntityVec<RegionId, Region>,
    pub funcs: Vec<Func>,
    /// The runtime `JSScript*` of each script a `guard.script` names
    /// (§5.5). Not printed: a module parsed from text has none.
    pub script_addrs: BTreeMap<crate::ids::ScriptId, u32>,
    /// The scripts in `script_addrs` that are class constructors, whose
    /// calls throw. Not printed.
    pub class_ctors: BTreeSet<crate::ids::ScriptId>,
    /// Restamp descriptors `restamp` ops index: the runtime helper's
    /// arguments (`stamp::restamp_args`: layout, field count, kept bits,
    /// prefix keys + 1). Not printed.
    pub restamps: Vec<[u32; 7]>,
}

impl Module {
    /// Whether the claim of `ty` can be false after `restamp r`. It moves an
    /// object from a layout to a longer one, so a claim that admits the shorter
    /// one has to admit both, also because the field regions of claims are told
    /// apart by their keys.
    pub fn restamp_ends(&self, r: u32, ty: &Type) -> bool {
        let Some(r) = self.restamps.get(r as usize) else { return false };
        let Some(claim) = ty.obj_info().and_then(|o| o.layout) else { return false };
        let admits = |k: u32| claim.keys.contains(&KeyRange::one(LayoutKey::new(k)));
        !admits(r[0]) && r[3..].iter().any(|&p| p != 0 && admits(p - 1))
    }

    pub fn intern_atom(&mut self, s: &[u16]) -> AtomId {
        if let Some((id, _)) = self.atoms.iter().find(|(_, a)| a.chars() == s) {
            return id;
        }
        self.atoms.push(JsString::from_chars(s.to_vec()))
    }

    pub fn intern_region(&mut self, r: Region) -> RegionId {
        if let Some((id, _)) = self.regions.iter().find(|(_, x)| **x == r) {
            return id;
        }
        self.regions.push(r)
    }

    pub fn func(&self, script: crate::ids::ScriptId) -> Option<&Func> {
        self.funcs.iter().find(|f| f.script == script)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn region_overlap() {
        let x = AtomId::from_u32(0);
        let y = AtomId::from_u32(1);
        let k = |lo, hi| {
            Some(KeyRange {
                lo: LayoutKey::new(lo),
                hi: LayoutKey::new(hi),
            })
        };
        let f = |name, keys| Region::Field { name, keys };
        assert!(f(x, k(1, 3)).overlaps(&f(x, k(3, 4))));
        assert!(!f(x, k(1, 2)).overlaps(&f(x, k(3, 4))));
        assert!(!f(x, k(1, 3)).overlaps(&f(y, k(1, 3))));
        assert!(f(x, None).overlaps(&f(x, k(9, 9))));
        assert!(!f(x, None).overlaps(&f(y, None)));
        assert!(!f(x, None).overlaps(&Region::Elements(None)));
        let r = |n| Region::Elements(Some(RegionRoot::new(n)));
        assert!(!r(1).overlaps(&r(2)));
        assert!(Region::Elements(None).overlaps(&r(2)));
        assert!(!Region::Elements(None).overlaps(&Region::ArrayLength(None)));
        assert!(Region::TypedArrayData(TaKind::Int8).overlaps(&Region::TypedArrayData(TaKind::Uint8)));
        assert!(Region::Unknown.overlaps(&Region::Env(EnvSlot::new(0))));
        // Only the frame's own scope ops write its env slot.
        assert!(!Region::Unknown.overlaps(&Region::FrameEnv));
        assert!(Region::FrameEnv.overlaps(&Region::FrameEnv));
    }
}
