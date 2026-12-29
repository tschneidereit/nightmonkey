//! The JSOps-to-MIR builder (`docs/MIR.md` §8): locals, args, `this`
//! and the operand stack as SSA values, with the generic `js.*` ops as
//! the fallback. An op it does not model declines the script, which
//! then runs in baseline alone.
//!
//! **Types.** Every frame slot has an abstract type: a raw `I32`, `F64` or
//! `Bool`, or a boxed `Val` with a tag set. Each bytecode basic block
//! starts from fixed entry types (its MIR block's params), and those come
//! from a fixpoint: the builder runs over the whole script, recording the
//! types that flow into every block; where they are wider than the block's
//! current entry types, the entry types widen and the builder runs again.
//! The run in which nothing widens is the result, so the type policy
//! exists once, in the emitting code. The widening lattice is small
//! (`I32 < F64`, and everything else joins to `Val` of the union of tags),
//! so the fixpoint comes quickly.
//!
//! **Guard-at-defs.** Formals with an `arg_types` claim are guarded at the
//! entry root: int32 to `I32`, numeric to `F64`. A failing guard exits to
//! baseline at pc 0.
//!
//! **Exits.** Every fallible op's `fail` edge exits at its own pc with the
//! state from before the op, since nothing observable has happened (§5.1's
//! resume rule), and every throwing op's `err` edge goes to its pc's throw
//! block (§5.3). Both are shared per pc and carry the whole frame, boxed.

use std::collections::{BTreeMap, BTreeSet};

use crate::accum::{accumulators, int32_demand, Op, StackFlow};
use crate::bytecode::{BytecodeParser, JSOp, Script};
use crate::facts::Claim;
use crate::ids::{ArgIndex, Pc, ScriptId};
use crate::mir;
use crate::mir::func::{Edge, EdgeArg, FrameShape, LoopDecl, Root, RootKind};
use crate::mir::ops::{
    ArithOp, BindingCheck, BitOp, Cc, ConstVal, F64Op, JsBinop, JsCc, JsUnop, MathFn, NumRepr, Opcode,
    RtOp, UnboxKind,
};
use crate::mir::types::{
    FieldSet, IRange, KeyRange, LayoutClaim, LayoutState, ObjInfo, ObjKind, TagSet, Type as MType, I32_MAX, I32_MIN,
};
use crate::opsem::{PRIM_BIGINT, PRIM_INT32, PRIM_NULL, PRIM_UNDEFINED};
use crate::wasm::baseline::layout::{self, FrameLayout, StackDepths};
use crate::wasm::translate::{StampCtorIn, TranslateCtx};

type R<T> = Result<T, String>;

/// A frame slot's abstract type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    I32,
    F64,
    Bool,
    Val(TagSet),
    /// An object of one of `keys`' layouts, with its TYPES bit if the
    /// first flag says so and its SLOTS bit if the second does: the raw
    /// object (`obj{L…}`), proven by a guard that dominates (§4.3). The
    /// slot keeps the proof across joins and loops, so the field accesses
    /// through it take no guard of their own (an access with a slot
    /// prediction guards SLOTS where it is not yet proven).
    Obj(KeyRange, bool, bool),
    /// An object proven of `keys`' layouts before a fence that may have
    /// changed that (a call, a generic op): the raw object (`obj`). A
    /// field access through it guards the layout again, exiting on a miss
    /// (identity rarely changes), and refines the slot back to `Obj`.
    ObjHint(KeyRange),
    /// An object under construction for layout `key` with its first `n`
    /// fields added, TYPES held if the flag says so (MIR.md §2.3,
    /// `obj{Lkey constructing(n)}`, raw): made by an inlined `new`'s
    /// allocation, advanced by `init_field`, published by `publish_layout`
    /// once every field is there. Its field accesses below `n` are typed;
    /// a fence (anything that may reach the object) demotes it to a boxed
    /// object, which the rest of the constructor treats generically.
    Ctor(u32, FieldSet, bool),
    /// A native object (`obj{Native}`, raw): its elements are addressable
    /// (`load_elem`, `store_elem`). Immutable, so no fence kills it.
    Native,
    /// A typed array of this kind (`obj{TypedArray(k)}`, raw): its
    /// elements are `load_ta`/`store_ta`. Immutable.
    Ta(crate::opsem::TaKind),
    /// A closure of this script (boxed, `val{object}`): made by a
    /// `Lambda` here, or the caller's for a formal of a callee built for
    /// inlining at a call passing one (the context-sensitive target: a
    /// call of it has exactly this callee).
    Fn(ScriptId),
    /// The symbol of this private name (boxed), after `check.private`.
    PrivateKey(mir::entity::AtomId),
    /// A local, formal or rval that is dead here (never read before it is
    /// next written): no value, no block param. An exit passes it as
    /// `const.val dead`.
    Dead,
}

/// A number's raw representation, for arithmetic.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Num {
    I32,
    F64,
}

/// Whether `typeof` a value with a tag in `tags` is the type `ty` (a `JSType`),
/// if the tag settles it. An object's type depends on its class: it may be
/// callable, or emulate `undefined`.
fn typeof_by_tags(tags: TagSet, ty: u8) -> Option<bool> {
    let prims = match ty {
        0 => TagSet::prims(PRIM_UNDEFINED),
        1 => TagSet::prims(PRIM_NULL),
        2 => TagSet::NONE,
        3 => TagSet::STRING,
        4 => TagSet::NUMBER,
        5 => TagSet::BOOLEAN,
        6 => TagSet::prims(crate::opsem::PRIM_SYMBOL),
        7 => TagSet::prims(PRIM_BIGINT),
        _ => return None,
    };
    let possible = if ty <= 2 { prims.union(TagSet::OBJECT) } else { prims };
    if tags.magic {
        None
    } else if tags.is_nonempty_subset_of(prims) {
        Some(true)
    } else if !tags.is_empty() && tags.intersect(possible).is_empty() {
        Some(false)
    } else {
        None
    }
}

impl Ty {
    fn mir(self) -> MType {
        match self {
            Ty::I32 => MType::I32_TOP,
            Ty::F64 => MType::F64_TOP,
            Ty::Bool => MType::Bool,
            Ty::Val(t) => MType::val(t),
            Ty::Fn(_) => MType::val(TagSet::OBJECT),
            Ty::PrivateKey(_) => MType::val(TagSet::prims(crate::opsem::PRIM_SYMBOL)),
            Ty::Obj(keys, types, slots) => MType::Obj(ObjInfo {
                layout: Some(LayoutClaim {
                    keys,
                    types,
                    slots,
                    closed: false,
                    state: LayoutState::Published,
                }),
                ..ObjInfo::TOP
            }),
            Ty::ObjHint(_) => MType::OBJ_TOP,
            Ty::Ctor(key, n, types) => MType::Obj(ObjInfo {
                layout: Some(LayoutClaim {
                    keys: KeyRange::one(crate::ids::LayoutKey::new(key)),
                    types,
                    slots: true,
                    closed: false,
                    state: LayoutState::Constructing(n),
                }),
                ..ObjInfo::TOP
            }),
            Ty::Native => MType::Obj(ObjInfo::kind(ObjKind::Native)),
            Ty::Ta(k) => MType::Obj(ObjInfo::kind(ObjKind::TypedArray(k))),
            Ty::Dead => unreachable!("a dead slot has no type"),
        }
    }

    fn tags(self) -> TagSet {
        match self {
            Ty::I32 => TagSet::INT32,
            Ty::F64 => TagSet::NUMBER,
            Ty::Bool => TagSet::BOOLEAN,
            Ty::Val(t) => t,
            Ty::Obj(..) | Ty::ObjHint(_) | Ty::Ctor(..) | Ty::Native | Ty::Ta(_) | Ty::Fn(_) => TagSet::OBJECT,
            Ty::PrivateKey(_) => TagSet::prims(crate::opsem::PRIM_SYMBOL),
            Ty::Dead => TagSet::NONE,
        }
    }

    fn join(self, o: Ty) -> Ty {
        match (self, o) {
            (a, b) if a == b => a,
            (Ty::Dead, x) | (x, Ty::Dead) => x,
            (Ty::I32, Ty::F64) | (Ty::F64, Ty::I32) => Ty::F64,
            (Ty::Obj(k1, t1, s1), Ty::Obj(k2, t2, s2)) => Ty::Obj(k1.hull(&k2), t1 && t2, s1 && s2),
            (Ty::Ctor(k1, n1, t1), Ty::Ctor(k2, n2, t2)) if k1 == k2 && n1 == n2 => Ty::Ctor(k1, n1, t1 && t2),
            (Ty::Obj(k1, ..) | Ty::ObjHint(k1), Ty::Obj(k2, ..) | Ty::ObjHint(k2)) => {
                Ty::ObjHint(k1.hull(&k2))
            }
            (a, b) => Ty::Val(a.tags().union(b.tags())),
        }
    }

    /// Whether a value of type `self` can be passed where `o` is expected
    /// (after `convert`). Anything fits a dead slot.
    fn fits(self, o: Ty) -> bool {
        o == Ty::Dead || (self != Ty::Dead && self.join(o) == o)
    }

    /// The raw number representation this type unboxes to without a
    /// check, if it is a number.
    fn num(self) -> Option<Num> {
        match self {
            Ty::I32 => Some(Num::I32),
            Ty::F64 => Some(Num::F64),
            Ty::Val(t) if t.is_nonempty_subset_of(TagSet::INT32) => Some(Num::I32),
            Ty::Val(t) if t.is_nonempty_subset_of(TagSet::NUMBER) => Some(Num::F64),
            _ => None,
        }
    }
}

/// The representation a numeric claim is speculated in (§8's
/// guard-at-defs): int32 for an int32-only claim; with `int_first`, also
/// for a number claim with int32 in it that is not flagged double-first,
/// exiting on a double; f64
/// for other number claims. `None` for anything else. Int-first suits
/// formals, element and name reads (indices, digits, counters: crypto's
/// am3 gains 17%); property reads and call results often hold doubles
/// the claim does not flag (raytrace's vectors), and an exit per double
/// costs far more than the ToInt32s int-first saves.
/// An element access whose key MIR knows is a non-index string constant is
/// built as the property access of that name.
const CONST_KEY_PROPS: bool = true;

const SPECULATE_INT_FIRST: bool = true;

/// Whether a dense element load's miss (a hole, out of bounds) exits
/// rather than running the generic read and rejoining, where no typed
/// array can reach the site (`elem_poly_sites`: the bundle references no
/// typed-array constructor), so a native receiver is one with dense
/// elements and a miss is rare. Where one can, the generic read stays: a
/// typed array the analysis took for an array misses every time, and an
/// exit per execution costs far more than the facts the rejoin kills
/// (pdfjs's FlateStream_getCode: 1.5M exits).
const ELEM_LOAD_EXITS: bool = true;

/// Whether a dense element store neither the inline arms nor the
/// runtime's append can do (a hole under indexed prototypes, frozen
/// elements) exits rather than running the generic store and rejoining,
/// at a site as `ELEM_LOAD_EXITS` has them.
const ELEM_STORE_EXITS: bool = true;

/// Whether stamped literal sites build `lit.new` and `lit.init`
/// (MIR-MEMORY.md §4) rather than `js.rt.newobject` and `js.rt.initprop`.
const LIT_OPS: bool = true;

/// Whether the generic runtime ops (`js.rt`, `js.throw`, `js.typeof`)
/// are built.
const RT_OPS: bool = true;

/// A `switch` over string constants (`SWITCH_STR_MIN` cases or more in a
/// row) as one `switch.str` rather than a chain of `===`s.
const SWITCH_STR: bool = true;
const SWITCH_STR_MIN: usize = 3;

/// Whether `T.apply(this, arguments)` forwards the actuals.
const APPLY_FWD: bool = true;
/// Whether an arguments object read only for its length and elements is
/// elided (`compute_args_reads`).
const ARGS_READS: bool = true;

/// Whether `T.call(thisArg, args…)` inlines its resolved targets.
const CALL_FWD: bool = true;

/// Whether an inlined `new` builds its constructor for a `this` of the
/// constructing type (MIR.md §2.3, `Ty::Ctor`).
const CTOR_TYPES: bool = true;

/// Whether scripts that read their actuals are built.
const ACTUALS: bool = true;

fn num_claim_ty(claim: crate::facts::Claim, int_first: bool) -> Option<Ty> {
    let prims = claim.prims();
    if claim.is_none() || claim.is_object() || prims.is_empty() {
        None
    } else if prims.subset_of(PRIM_INT32)
        || (SPECULATE_INT_FIRST
            && int_first
            && prims.subset_of(crate::opsem::NUM)
            && prims.intersects(PRIM_INT32)
            && !claim.double_first())
    {
        Some(Ty::I32)
    } else if prims.subset_of(crate::opsem::NUM) {
        Some(Ty::F64)
    } else {
        None
    }
}

impl<'a> Shape<'a> {
    /// Whether the script is a self-hosted builtin (not a function in one).
    fn self_hosted(&self) -> bool {
        self.ctx.source.selfhosted.iter().any(|(id, _)| id.id() == self.sid.get())
    }

    /// Whether callee `k` is small enough to inline at `pc` among
    /// `ntargets` targets: 150 bytes of bytecode for one
    /// target (200 in a loop), 500 each for several.
    /// Layout `cls`'s field `name`: its slot and value claim, from the
    /// layout rows (`this_layouts_in`).
    fn layout_field(&self, cls: u32, name: crate::ids::NameId) -> Option<(u32, crate::facts::Claim)> {
        let mut cache = self.layout_fields.borrow_mut();
        let m = cache.get_or_insert_with(|| {
            let mut m: BTreeMap<u32, BTreeMap<crate::ids::NameId, (u32, crate::facts::Claim)>> = BTreeMap::new();
            for li in self.ctx.this_layouts_in.values() {
                let e = m.entry(li.layout_id).or_default();
                for (i, &n) in li.fields.iter().enumerate() {
                    let claim = li.masks.get(i).copied().unwrap_or(crate::facts::Claim::NONE);
                    e.entry(n).or_insert((u32::try_from(i).unwrap(), claim));
                }
            }
            m
        });
        m.get(&cls)?.get(&name).copied()
    }

    /// Every class whose layout types field `name` (a class word's
    /// identity, layout key + 1), with its type for it; made on first use.
    fn name_classes(&self, name: crate::ids::NameId) -> std::rc::Rc<Vec<(u32, TagSet)>> {
        if let Some(v) = self.name_classes.borrow().get(&name) {
            return v.clone();
        }
        let v: Vec<(u32, TagSet)> = crate::wasm::mir::stamp::field_classes(self.ctx, name)
            .into_iter()
            .map(|(k, c)| (k, claim_tags(c)))
            .collect();
        let v = std::rc::Rc::new(v);
        self.name_classes.borrow_mut().insert(name, v.clone());
        v
    }

    /// TYPES where layout `k` predicts a type for any field
    /// (`layout_types_bit`).
    fn types_bit(&self, k: u32) -> u32 {
        crate::wasm::mir::stamp::layout_types_bit(self.ctx, k)
    }

    /// A construct site's allocation word (`typed_alloc_word`).
    fn alloc_word(&self, mono: Option<ScriptId>, site: crate::ids::Site) -> u32 {
        crate::wasm::mir::stamp::typed_alloc_word(self.ctx, mono, site)
    }

    /// Whether a call of script `k` may go straight to its compiled body:
    /// not a class constructor, generator or
    /// async function.
    fn direct_ok(&self, k: ScriptId) -> bool {
        matches!(
            self.ctx.source.object(crate::source::SourceObjectId::new(k.get())),
            crate::source::SourceObject::Script(ks) if !ks.is_class_ctor && !ks.is_generator_or_async
        )
    }

    /// Callee `k` built for inlining here (§5.5), if it may be: an
    /// inline-eligible script that is not this one, not a constructor
    /// that stamps its `this`, and small enough once built.
    fn callee(&self, k: ScriptId, ictx: InlineCtx) -> Option<std::rc::Rc<super::inline::Callee>> {
        self.callee_ctx(k, &[], None, None, ictx)
    }

    /// `callee`, built knowing which of its formals the call passes a
    /// known closure in (`Ty::Fn`, by formal; missing ones none), and for
    /// a `this` under construction (`Ty::Ctor` of these parts) where the
    /// call passes one: context-sensitive in the closures it passes and
    /// the receiver's construction state, and built where `ictx` says.
    fn callee_ctx(
        &self,
        k: ScriptId,
        fns: &[Option<ScriptId>],
        this_ctor: Option<(u32, FieldSet, bool)>,
        this_obj: Option<ThisObj>,
        ictx: InlineCtx,
    ) -> Option<std::rc::Rc<super::inline::Callee>> {
        let mut fns = fns.to_vec();
        while fns.last() == Some(&None) {
            fns.pop();
        }
        let key = (k, fns, this_ctor, this_obj, ictx);
        if let Some(c) = self.callees.borrow().get(&key) {
            return c.clone();
        }
        let c = self.build_callee(k, &key.1, this_ctor, this_obj, ictx).map(std::rc::Rc::new);
        self.callees.borrow_mut().insert(key, c.clone());
        c
    }

    fn build_callee(
        &self,
        k: ScriptId,
        fns: &[Option<ScriptId>],
        this_ctor: Option<(u32, FieldSet, bool)>,
        this_obj: Option<ThisObj>,
        ictx: InlineCtx,
    ) -> Option<super::inline::Callee> {
        if k == self.sid {
            return None;
        }
        let names = self.names?;
        let crate::source::SourceObject::Script(ks) =
            self.ctx.source.object(crate::source::SourceObjectId::new(k.get()))
        else {
            return None;
        };
        if !super::inline_eligible(self.ctx, k, ks) {
            return None;
        }
        let nargs = usize::from(ks.nargs);
        let fns: Vec<Option<ScriptId>> = fns.iter().copied().take(nargs).collect();
        let (mut mm, f, this_out, sites) = match build_at(self.ctx, names, k, ks, false, ictx, &fns, this_ctor, this_obj) {
            Ok(r) => r,
            Err(_) => return None,
        };
        mm.script_addrs.insert(k, ks.addr);
        if ks.is_class_ctor {
            mm.class_ctors.insert(k);
        }
        let max_depth = StackDepths::compute(ks).ok()?.max;
        let fenced = super::inline::fenced(&f, &mm);
        Some(super::inline::Callee {
            mm,
            f,
            max_depth,
            fenced,
            this_out,
            sites,
            reads_actuals: layout::reads_actuals(ks),
        })
    }
}

/// A constructor's leading field stores of its formals, as its bytecode
/// has them: after `FunctionThis; SetLocal L; Pop`, a run of `GetLocal L;
/// GetArg j; SetProp name; Pop`. Each entry is (the name's gcthing index,
/// the formal, the `SetProp`'s pc). A `new` inlining the constructor makes
/// the object with these fields (`new_this.init`) and builds the body for
/// it, skipping the stores; both sides read this one scan.
pub(super) fn ctor_formal_prefix(script: &Script) -> Vec<(u32, u16, Pc)> {
    let mut p = script.parser();
    let pc_of = |p: &BytecodeParser| Pc::new(u32::try_from(script.bytecode.len() - p.remaining()).unwrap());
    let mut out = vec![];
    if p.next_op() != Some(JSOp::FunctionThis) || p.next_op() != Some(JSOp::SetLocal) {
        return out;
    }
    let Some(local) = p.next_uint24() else { return out };
    if p.next_op() != Some(JSOp::Pop) {
        return out;
    }
    loop {
        if p.next_op() != Some(JSOp::GetLocal) || p.next_uint24() != Some(local) {
            return out;
        }
        if p.next_op() != Some(JSOp::GetArg) {
            return out;
        }
        let Some(arg) = p.next_uint16() else { return out };
        let pc = pc_of(&p);
        if !matches!(p.next_op(), Some(JSOp::SetProp | JSOp::StrictSetProp)) {
            return out;
        }
        let Some(name) = p.next_uint32() else { return out };
        if p.next_op() != Some(JSOp::Pop) {
            return out;
        }
        out.push((name, arg, pc));
    }
}

/// A property access the analysis predicts: the receiver's layouts
/// `[lo, hi]`, and whether the field's predicted type is backed by the
/// stamp's TYPES bit: with it set on a valid stamp, every field holds a
/// value of its layout's predicted type (any type), so a read is of that
/// type unchecked.
#[derive(Clone, Copy, Debug)]
struct TypedSite {
    lo: u32,
    hi: u32,
    types: bool,
    /// The analysis's value claim, to guard at the def when the stamp
    /// does not back it (`!types`).
    claim: crate::facts::Claim,
    /// The field's predicted type over the layouts: what a read is (their
    /// union), and what a store must be to keep TYPES on every one of
    /// them (their intersection).
    load_tags: TagSet,
    store_tags: TagSet,
    /// Whether the field has a slot prediction (its layouts' rows place
    /// it): its access then needs SLOTS proven, and reads the slot; one
    /// without finds the slot through an IC, under TYPES alone.
    slotted: bool,
}

impl TypedSite {
    fn claim_ty(&self) -> MType {
        if self.types {
            MType::val(self.load_tags)
        } else {
            MType::VAL_TOP
        }
    }
}

/// The tags a likelier claim admits.
fn claim_tags(c: crate::facts::Claim) -> TagSet {
    TagSet {
        prims: c.prims(),
        object: c.bits() & crate::facts::Claim::OBJECT.bits() != 0,
        magic: false,
    }
}

/// A frame slot: the SSA value holding it now, and its type.
#[derive(Clone, Copy, Debug)]
struct Slot {
    v: mir::Value,
    ty: Ty,
}

impl Slot {
    /// A dead slot (`Ty::Dead`): its value is never used.
    fn dead() -> Slot {
        Slot {
            v: mir::Value::from_u32(u32::MAX),
            ty: Ty::Dead,
        }
    }
}

/// Build the MIR body for `script`, or decline with a reason.
pub fn build<'a>(
    ctx: &'a TranslateCtx<'a>,
    names: &'a crate::ids::Names,
    sid: ScriptId,
    script: &'a Script,
    is_global: bool,
    inlining: bool,
) -> Result<(mir::Module, mir::Func), String> {
    let ictx = if inlining { InlineCtx::ROOT } else { InlineCtx { budget: 0, ..InlineCtx::ROOT } };
    build_at(ctx, names, sid, script, is_global, ictx, &[], None, None).map(|(m, f, _, _)| (m, f))
}

/// Element accesses the analysis predicts on arrays, with int32 keys, are
/// `load_elem`/`store_elem` on a native receiver.
const NATIVE_ELEMS: bool = true;

/// Element accesses the analysis predicts on typed arrays are
/// `load_ta`/`store_ta`.
const TA_ELEMS: bool = true;

/// A loop-invariant array's receiver guard is hoisted to the loop's entry.
const HOIST_NATIVE: bool = true;

/// Scripts whose mapped `arguments` alias formals are built: the formals
/// are read and written through the object.
const MAPPED_ARGS: bool = true;

/// `new` of a site's one constructor is inlined.
const INLINE_CONSTRUCT: bool = true;

/// Typed field accesses exit on a dirty IC arm rather than rejoin.
const DIRTY_EXITS: bool = true;

/// A generic numeric op or compare whose operands are not predicted
/// objects is `prim.*`, exiting where an operand would call user code.
const PRIM_OPS: bool = true;

/// A wrapper constructor's forward of its `this` under construction exits
/// where the target is not the one resolved for the copy, or the `.apply`
/// is not the builtin (no generic op sees the object).
const CTOR_FWD_EXITS: bool = true;

/// An inlined `new F()` of a layout constructor allocates `this` from
/// `F.prototype` (`new_this`), which runs no code, instead of the generic
/// `create_this`.
const NEW_THIS: bool = true;

/// A generic element read is a data read (`getelem.data`), exiting where
/// the read would run code.
const ELEM_DATA: bool = true;

/// A by-name property read whose name no known getter has is a data read
/// (`getprop.data`), exiting where the lookup would run code.
const DATA_GETS: bool = true;

/// A type test a branch consumes narrows the tested value on the branch
/// it proves (`fuse_test`).
const NARROW_TESTS: bool = true;

/// Paths of properties from a global (`A.b.c`) read through a cell
/// (`path.load`).
const PATH_CELLS: bool = true;

/// A global the analysis predicts holds one function (`gname_fns`) is
/// read as that function behind its value fuse's predicted state
/// (`check.binding.fn`).
const PREDICTED_GNAMES: bool = true;
/// Reads of predicted methods through their cells (`method.load`).
const METHOD_LOADS: bool = true;
/// Callees inlined at a receiver of a proven type are built for it.
const TYPED_THIS: bool = true;

/// An inlined `new` of a constructor whose body starts by storing its
/// formals into its first fields makes the object with them
/// (`new_this.init`), the body built to skip those stores.
const PREFILL_INITS: bool = true;

/// A call of a known single callee not inlined gets a direct arm
/// (`attach_targets`).
const DIRECT_CALLS: bool = true;

/// A call of a closure the frame knows (`Ty::Fn`) has exactly its script
/// as callee, and a callee built for inlining knows its formals' closures.
const CALL_KNOWN_FNS: bool = true;

/// How many likely callees a call not inlined gets direct arms for.
const MAX_DIRECT_TARGETS: usize = 4;


/// A generic element op at a polymorphic typed-array site probes the
/// typed-array kinds (`ta_poly`).
const TA_POLY: bool = true;

/// Property stores keep TYPES for a value of the field's predicted type
/// (`field_claim`), and reads under TYPES are of that type.
const FIELD_MASKS: bool = true;

/// How many classes a store lists (`field_claim`) before it names only
/// the receiver's predicted ones.
const MAX_STORE_CLASSES: usize = crate::wasm::mir::stamp::MAX_STORE_CLASSES;

/// Receivers the analysis hints one class for get typed sites
/// (`hinted_site`).
const CLS_HINTS: bool = true;

/// `Math.<fn>(...)` calls are typed ops behind a native check (`math_call`).
const MATH_CALLS: bool = true;

/// The Math functions `math_call` types, by property name.
fn math_fn_named(s: &str) -> Option<MathFn> {
    Some(match s {
        "abs" => MathFn::Abs,
        "floor" => MathFn::Floor,
        "ceil" => MathFn::Ceil,
        "trunc" => MathFn::Trunc,
        "sqrt" => MathFn::Sqrt,
        "fround" => MathFn::Fround,
        "min" => MathFn::Min,
        "max" => MathFn::Max,
        "pow" => MathFn::Pow,
        "sin" => MathFn::Sin,
        "cos" => MathFn::Cos,
        _ => return None,
    })
}

fn math_fn_name(m: MathFn) -> &'static str {
    match m {
        MathFn::Abs => "abs",
        MathFn::Floor => "floor",
        MathFn::Ceil => "ceil",
        MathFn::Trunc => "trunc",
        MathFn::Sqrt => "sqrt",
        MathFn::Fround => "fround",
        MathFn::Min => "min",
        MathFn::Max => "max",
        MathFn::Pow => "pow",
        MathFn::Sin => "sin",
        MathFn::Cos => "cos",
        _ => "?",
    }
}

/// Generic ops keep proven layouts on their clean edge (`js_keep`).
const KEEP_ON_CLEAN: bool = true;

/// Syntactic globals read and written as `load_gname`/`store_gname`
/// behind `check.binding` (§3).
const TYPED_GNAMES: bool = true;

/// `a.length` of a receiver the builder has array evidence for is
/// `length.array` behind `guard.kind Array` (§7).
const LENGTH_ARRAY: bool = true;

/// Guard a method's `this` to its predicted layouts at `FunctionThis`.
const THIS_ENTRY_GUARD: bool = true;

/// How deep inlining nests below a call site in a loop, and below one not
/// in a loop (the root site's).
const MAX_INLINE_DEPTH_LOOP: u32 = 8;
const MAX_INLINE_DEPTH: u32 = 4;
/// The most sites one function splices, its callees' own included,
/// counted depth-first.
const MAX_INLINE_SITES: u32 = crate::constants::MAX_INLINE_SITES;
/// Self-hosting intrinsics that are natives, without a faster way to call them,
/// and functions for which the runtime has a faster version.
const NATIVE_INTRINSICS: &[&str] = &[
    "CanOptimizeArraySpecies",
    "CopyDataProperties",
    "CopyDataPropertiesUnfiltered",
    "GetNextMapEntryForIterator",
    "GetNextSetEntryForIterator",
    "GuardToMapObject",
    "GuardToSetObject",
    "IsOptimizableRegExpObject",
    "IsRegExpPrototypeOptimizable",
    "NewArrayIterator",
    "RegExpGetSubstitution",
    "RegExpHasCaptureGroups",
    "RegExpSearcherLastLimit",
    "StringSplitString",
    "SubstringKernel",
    "UnsafeGetInt32FromReservedSlot",
    "UnsafeGetReservedSlot",
    "UnsafeGetStringFromReservedSlot",
    "UnsafeSetReservedSlot",
    "std_Array",
];
/// The deepest loop nest in which a self-hosted array function is inlined.
const MAX_BUILTIN_NEST: u32 = 1;
/// The most targets a call site inlines (a guard chain on the script).
const MAX_INLINE_TARGETS: usize = crate::constants::MAX_INLINE_TARGETS;
/// Splice fuel (100000 waffle values, at the
/// ~4 values a MIR instruction lowers to): past this many instructions a
/// function splices nothing more, but callees of at most
/// `SMALL_SPLICE_BC` bytes, up to the harder line.
const SPLICE_FUEL_INSTS: usize = 25_000;
const SMALL_SPLICE_BC: usize = 160;
const SMALL_SPLICE_FUEL_INSTS: usize = 60_000;

/// `build`, as the callee of an inlining `depth` levels down.
fn build_at<'a>(
    ctx: &'a TranslateCtx<'a>,
    names: &'a crate::ids::Names,
    sid: ScriptId,
    script: &'a Script,
    is_global: bool,
    ictx: InlineCtx,
    formal_fns: &[Option<ScriptId>],
    this_ctor: Option<(u32, FieldSet, bool)>,
    this_obj: Option<ThisObj>,
) -> Result<(mir::Module, mir::Func, Option<(u32, FieldSet, bool)>, u32), String> {
    if is_global {
        return Err("global script".into());
    }
    // A MIR script carries two bodies (MIR and baseline). An
    // Emscripten-sized function would dominate the batch's memory and
    // compile time for little gain, so it stays in baseline.
    const MAX_MIR_BYTECODE: usize = 32 * 1024;
    if script.bytecode.len() > MAX_MIR_BYTECODE {
        return Err(format!(
            "too large for MIR ({} bytecode bytes)",
            script.bytecode.len()
        ));
    }
    let fl = FrameLayout::of(script);
    // A resume re-enters with no actuals (`EnterNightResume`), which a
    // body reading them past its formals cannot rebase over.
    if script.is_generator_or_async && fl.rebase_vp {
        return Err("generator reading its actuals".into());
    }
    // A mapped arguments object aliases the formals. With no formals there
    // is nothing to alias, and the object (made by the runtime, which maps
    // by the callee) is an unmapped one plus `callee`: scheme runtimes'
    // variadic `sc_list`, prototype.js's `Class.create` wrapper.
    if script.has_mapped_args && script.nargs > 0 && !MAPPED_ARGS {
        return Err("mapped arguments".into());
    }
    if !ACTUALS && fl.rebase_vp {
        return Err("reads actuals".into());
    }
    let depths = StackDepths::compute(script).map_err(|e| format!("stack depths ({e})"))?;
    let mut shape = Shape::of(ctx, sid, script, fl, depths)?;
    shape.names = Some(names);
    shape.apply_fwd = crate::wasm::translate::compute_apply_fwd_pcs(script, &ctx.facts.apply_sites, sid.get())
        .filter(|s| APPLY_FWD && !s.is_empty());
    if shape.apply_fwd.is_none() && ARGS_READS {
        let length: Vec<u16> = "length".encode_utf16().collect();
        let is_length = |n: u32| {
            script.gcthings.get(n as usize).is_some_and(|&gc| {
                !gc.is_other()
                    && matches!(ctx.source.object(gc), crate::source::SourceObject::String(s) if s.chars() == length.as_slice())
            })
        };
        // A closed-over formal lives in the environment, where a mapped
        // arguments object would see another function's write to it.
        let formals_closed_over = script.body_scope.is_none_or(|b| match ctx.source.object(b) {
            crate::source::SourceObject::Scope(sd) => {
                sd.bindings.iter().take(usize::from(script.nargs)).any(|&(_, _, slot)| slot.is_some())
                    || sd.bindings.len() < usize::from(script.nargs)
            }
            _ => true,
        });
        shape.args_reads = crate::wasm::translate::compute_args_reads(script, &is_length, formals_closed_over);
        if shape.args_reads.is_none() {
            // The number of arguments of a `super(...rest)` has to be known.
            let spreads = ictx.argc.is_some() && script.is_derived_class_ctor();
            shape.args_reads = crate::wasm::translate::compute_rest_reads(script, &is_length, spreads);
            shape.elided_rest = shape.args_reads.as_ref().map(|_| u32::from(script.nargs) - 1);
        }
    }
    shape.inline_depth = ictx.depth;
    shape.ictx = ictx;
    shape.formal_fns = formal_fns.to_vec();
    shape.this_ctor = this_ctor;
    shape.this_obj = this_obj;
    // Its own layout's `this` with fields already: only a `new` that made
    // them from the leading stores (`inline_construct`); no other builder
    // enters a constructor's body with its own object under construction
    // past its start.
    if let Some((key, n, _)) = this_ctor.filter(|&(_, n, _)| n != FieldSet::EMPTY) {
        let n = n.as_prefix().map_or(0, |n| n as usize);
        if n > 0 && ctx.stamp_ctors_in.get(&sid).is_some_and(|si| si.layout_id == key) {
            let pre = ctor_formal_prefix(script);
            if pre.len() >= n {
                shape.prefill_pcs = pre[..n].iter().map(|&(_, _, pc)| pc).collect();
            }
        }
    }
    for (i, &gc) in script.gcthings.iter().enumerate() {
        if gc.is_other() {
            continue;
        }
        if let crate::source::SourceObject::String(s) = ctx.source.object(gc) {
            let Some(n) = names.lookup(s.chars()) else {
                continue;
            };
            let i = u32::try_from(i).unwrap();
            if let Some(fg) = ctx.fused_gnames.get(&n) {
                shape.fused.insert(i, *fg);
            }
            if let Some(c) = ctx.facts.gname_types.get(&n) {
                shape.gname_types.insert(i, *c);
            }
            if let Some(&bid) = ctx.syn_gnames.get(&n) {
                shape.syn_bids.insert(i, bid);
            }
        }
    }
    let mut table: BTreeMap<Pc, Vec<Ty>> = BTreeMap::new();
    // Loop-header slots guarded on the way into their loop (§10.2), and those
    // that aren't, because their loop then brings back another type.
    let mut hoist: BTreeMap<(Pc, usize), Ty> = BTreeMap::new();
    let mut unhoisted: BTreeSet<(Pc, usize)> = BTreeSet::new();
    // Within a run, a block's entry types join every forward edge into it
    // (`Run::pending`), so a run misses only what a loop's back edges
    // bring. Each rerun widens some loop header's entry types, and there
    // are finitely many widenings; the bound is a backstop.
    for _ in 0..256 {
        let mut run = Run::new(&shape, &table, &hoist);
        run.build()?;
        let new_hoists: Vec<((Pc, usize), Ty)> = run
            .hoist_req
            .iter()
            .filter(|(k, _)| !hoist.contains_key(k) && !unhoisted.contains(k))
            .map(|(&k, &t)| (k, t))
            .collect();
        if !run.widen && new_hoists.is_empty() {
            let mm = std::mem::take(&mut run.mm);
            let this_out = run.this_out.flatten();
            let sites = run.inline_sites;
            return Ok((mm, run.finish(), this_out, sites));
        }
        let out = std::mem::take(&mut run.out);
        let misses = std::mem::take(&mut run.hoist_miss);
        drop(run);
        if !new_hoists.is_empty() {
            // Entry types only widen across runs: a narrower header starts
            // them over (each slot is hoisted at most once, so this terminates).
            hoist.extend(new_hoists);
            table.clear();
            continue;
        }
        // A request may come from a run whose types were still too narrow.
        for k in misses {
            hoist.remove(&k);
            unhoisted.insert(k);
        }
        for (pc, tys) in out {
            let e = table.entry(pc).or_insert_with(|| tys.clone());
            for (a, b) in e.iter_mut().zip(&tys) {
                *a = a.join(*b);
            }
        }
    }
    Err("BUG: type fixpoint did not converge".into())
}

/// What the runs share: the script's decoded shape.
/// A callee build's context (`callee_in`): the script, the known closures
/// its formals receive, and the constructing `this` it receives, if any.
type CalleeKey = (ScriptId, Vec<Option<ScriptId>>, Option<(u32, FieldSet, bool)>, Option<ThisObj>, InlineCtx);

/// A published object the inlining call passes as `this`, of a type its
/// guards proved: layouts `lo..=hi` (ids), TYPES, SLOTS. The callee is
/// built for it, its own `this` guard (the method's `this_layouts`)
/// subsumed where the type proves it.
type ThisObj = (u32, u32, bool, bool);

/// Where a callee is built for inlining: its
/// depth, the sites it may splice itself, whether the root call site is
/// in a loop (which sets the depth cap), and the loop nest around it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct InlineCtx {
    depth: u32,
    budget: u32,
    root_in_loop: Option<bool>,
    outer_nest: u32,
    /// The call site entering a callee whose forward sites the analysis
    /// resolves per entry (`apply_targets_in`: a shared wrapper's
    /// `this.initialize.apply(this, arguments)`), for them; else `None`,
    /// so other callees are built once whatever the site.
    entry: Option<crate::ids::Site>,
    /// For the constructor of a derived class: what its `super` call allocates.
    new_target: Option<SuperAlloc>,
    /// For a callee that reads its actuals: how many there are, if known.
    argc: Option<u32>,
}

/// The object that a `new` of a derived class makes in a `super` call: the script
/// of `new.target`, and the slots and class word of the allocation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct SuperAlloc {
    script: ScriptId,
    nslots: u32,
    word: u32,
}

impl InlineCtx {
    const ROOT: InlineCtx = InlineCtx {
        depth: 0,
        budget: MAX_INLINE_SITES,
        root_in_loop: None,
        outer_nest: 0,
        entry: None,
        new_target: None,
        argc: None,
    };
}

struct Shape<'a> {
    ctx: &'a TranslateCtx<'a>,
    sid: ScriptId,
    script: &'a Script,
    nargs: u32,
    nlocals: u32,
    depths: StackDepths,
    ops: Vec<Op>,
    leaders: std::collections::BTreeSet<Pc>,
    /// The iterator steps (`layout::iter_steps`).
    iter_steps: BTreeMap<Pc, Pc>,
    iter_dones: BTreeMap<Pc, Pc>,
    destructuring_steps: BTreeMap<Pc, layout::DestructuringStep>,
    spreads: BTreeMap<Pc, layout::Spread>,
    /// The iterator starts (`layout::iter_starts`).
    iter_starts: BTreeMap<Pc, Pc>,
    /// The tests of elements that are read next (`layout::in_elems`).
    in_elems: BTreeMap<Pc, Pc>,
    /// The element reads whose value is tested (`layout::tested_elems`).
    tested_elems: BTreeSet<Pc>,
    /// The locals that leaving a scope clears (`layout::cleared_locals`).
    cleared_locals: BTreeSet<u32>,
    /// Loop intervals `[header, end)`.
    loops: BTreeMap<Pc, Pc>,
    /// Per pc, which of the frame's first `frame_len` slots (`this`,
    /// formals, locals, rval) are live on entry to the op there: read
    /// before they are next written, on some path.
    live: BTreeMap<Pc, Vec<bool>>,
    /// The arithmetic ops whose result only ever reaches ToInt32 (`|`, `&`,
    /// `^`, shifts, or another such op): their int32 form can wrap instead of
    /// checking for overflow (§10.6's numeric demand).
    wrap_ok: std::collections::BTreeSet<Pc>,
    /// Per arithmetic op: the ops in `wrap_ok` that make its operands.
    wrap_operands: BTreeMap<Pc, [Option<Pc>; 2]>,
    /// The loop-header slots that are `F64` where they would be `I32`
    /// ([`accumulators`]).
    accumulators: std::collections::BTreeSet<(Pc, usize)>,
    /// Per gcthing index naming a fused global: its fuse and literal.
    fused: BTreeMap<u32, crate::wasm::translate::FusedGname>,
    /// Per gcthing index naming a global: the analysis's likely type
    /// (`gname_types`), guarded at the def.
    gname_types: BTreeMap<u32, crate::facts::Claim>,
    /// Per gcthing index naming a syntactic global: its binding row
    /// (`syn_gnames`), for `check.binding`/`load_gname`/`store_gname`.
    syn_bids: BTreeMap<u32, u32>,
    names: Option<&'a crate::ids::Names>,
    /// The `T.apply(this, arguments)` sites whose arguments object is
    /// never observed (`compute_apply_fwd_pcs`), if the script has
    /// them.
    apply_fwd: Option<rustc_hash::FxHashSet<Pc>>,
    /// The `.length` reads and `GetElem`s of an arguments object that has
    /// no other use (`compute_args_reads`), so it is never made either: a
    /// read is the frame's actual count or one of its actuals.
    args_reads: Option<rustc_hash::FxHashSet<Pc>>,
    /// If `args_reads` is for the array of the rest parameter instead, its index.
    elided_rest: Option<u32>,
    /// Whether the script is the constructor of a derived class.
    derived: bool,
    /// How deep in inlining this build is (0: a script's own).
    inline_depth: u32,
    /// Where this build is inlined (`InlineCtx::ROOT` for a script's own).
    ictx: InlineCtx,
    /// Callees built for inlining, by script; `None` if one cannot be.
    callees: std::cell::RefCell<BTreeMap<CalleeKey, Option<std::rc::Rc<super::inline::Callee>>>>,
    /// For a build for inlining at a call passing known closures: the
    /// formals holding one (`Ty::Fn`), by formal.
    formal_fns: Vec<Option<ScriptId>>,
    /// The object under construction the inlining call passes as `this`
    /// (`Ty::Ctor`: layout key, fields added, TYPES): the body is built
    /// for it, with no entry guard, as a context-sensitive callee build.
    this_ctor: Option<(u32, FieldSet, bool)>,
    /// The published object of a known type the inlining call passes as
    /// `this` (`ThisObj`).
    this_obj: Option<ThisObj>,
    /// A constructor built for its own `this` already holding its first
    /// fields (`new_this.init` made them from its leading stores): the pcs
    /// of those stores, which this build skips (`ctor_formal_prefix`).
    prefill_pcs: Vec<Pc>,
    /// `name_classes`, by name, made on first use.
    #[allow(clippy::type_complexity)]
    name_classes: std::cell::RefCell<BTreeMap<crate::ids::NameId, std::rc::Rc<Vec<(u32, TagSet)>>>>,
    /// The layout rows' fields, by layout (`layout_field`), made on first
    /// use.
    #[allow(clippy::type_complexity)]
    layout_fields: std::cell::RefCell<Option<BTreeMap<u32, BTreeMap<crate::ids::NameId, (u32, crate::facts::Claim)>>>>,
}

impl<'a> Shape<'a> {
    fn of(
        ctx: &'a TranslateCtx<'a>,
        sid: ScriptId,
        script: &'a Script,
        fl: FrameLayout,
        depths: StackDepths,
    ) -> R<Shape<'a>> {
        let ops = crate::accum::decode(script)?;
        let loops = crate::accum::loops(script);
        let live = layout::frame_liveness(script, fl.nargs, fl.nlocals);
        let flow = StackFlow::of(script, &ops);
        let wrap_ok = int32_demand(&flow, &ops);
        let wrap_operands = ops
            .iter()
            .filter(|o| matches!(o.op, JSOp::Add | JSOp::Sub | JSOp::Mul))
            .map(|o| (o.pc, [0, 1].map(|i| flow.operands[&o.pc][i].filter(|p| wrap_ok.contains(p)))))
            .collect();
        let accumulators = accumulators(&flow, script, &ops, &loops, fl.nargs).slots;
        Ok(Shape {
            ctx,
            sid,
            script,
            nargs: fl.nargs,
            nlocals: fl.nlocals,
            depths,
            ops,
            leaders: layout::leaders(script),
            iter_steps: layout::iter_steps(script),
            iter_dones: layout::iter_dones(script),
            destructuring_steps: layout::destructuring_steps(script),
            spreads: layout::spreads(script),
            iter_starts: layout::iter_starts(script),
            in_elems: layout::in_elems(script),
            tested_elems: layout::tested_elems(script),
            cleared_locals: layout::cleared_locals(script),
            loops,
            live,
            wrap_ok,
            wrap_operands,
            accumulators,
            fused: BTreeMap::new(),
            gname_types: BTreeMap::new(),
            syn_bids: BTreeMap::new(),
            names: None,
            apply_fwd: None,
            args_reads: None,
            elided_rest: None,
            derived: script.is_derived_class_ctor(),
            inline_depth: 0,
            ictx: InlineCtx::ROOT,
            callees: Default::default(),
            formal_fns: vec![],
            this_ctor: None,
            this_obj: None,
            prefill_pcs: vec![],
            name_classes: Default::default(),
            layout_fields: Default::default(),
        })
    }

    /// The op at `pc`, if one starts there.
    fn op_at(&self, pc: Pc) -> Option<JSOp> {
        let i = self.ops.binary_search_by_key(&pc, |o| o.pc).ok()?;
        Some(self.ops[i].op)
    }

    /// A parser positioned just after the opcode at `pc`.
    fn imms(&self, pc: Pc) -> BytecodeParser<'a> {
        let mut p = self.script.parser();
        p.advance(usize::try_from(pc.get()).unwrap() + 1)
            .expect("op in range");
        p
    }

    /// Whether the op after the one at `pc` consumes its result as
    /// `typeof` does (a name lookup then does not throw when unbound).
    fn next_is_typeof(&self, pc: Pc, op: JSOp) -> bool {
        let next = usize::try_from((pc + op.len()).get()).unwrap();
        self.script
            .bytecode
            .get(next)
            .and_then(|&b| JSOp::from_byte(b))
            .is_some_and(|o| matches!(o, JSOp::Typeof | JSOp::TypeofEq))
    }

    /// The entry type the analysis predicts for formal `i` (guard-at-defs).
    /// A formal some call leaves out takes none: its `undefined` would
    /// fail the entry guard on every such call.
    fn arg_claim(&self, i: u32) -> Ty {
        let rest = i + 1 == self.nargs && self.script.parser().opcodes().any(|op| op == JSOp::Rest);
        if rest || self.ctx.facts.omitted_formals.contains(&(self.sid, i)) {
            return Ty::Val(TagSet::ALL);
        }
        let claim = self
            .ctx
            .facts
            .arg_types
            .get(&(self.sid, ArgIndex::new(i + 1)))
            .copied()
            .unwrap_or(Claim::NONE);
        num_claim_ty(claim, true).unwrap_or(Ty::Val(TagSet::ALL))
    }
}

/// One run of the builder over the script.
struct Run<'s, 'a> {
    s: &'s Shape<'a>,
    table: &'s BTreeMap<Pc, Vec<Ty>>,
    /// Loop-header slots this run guards on the way into their loop, to
    /// their narrow type (`Native`, `Ta`).
    hoist: &'s BTreeMap<(Pc, usize), Ty>,
    /// Loop-header slots whose back edges bring a narrow object type where
    /// the header has a `Val`: guarded on entry in the next run.
    hoist_req: BTreeMap<(Pc, usize), Ty>,
    /// Slots of `hoist` for which a back edge brings a value of another type.
    hoist_miss: BTreeSet<(Pc, usize)>,
    /// By the pc of a `GetElem`, the element that `in_elem` or `table_next` read
    /// for it, or a hole.
    in_read: BTreeMap<Pc, mir::Value>,
    /// The last read of an entry that `table_next` left out of the array. Nothing up
    /// to there exits, because baseline code would read the array.
    entry_end: Option<Pc>,
    /// The types flowing into each block this run (joined).
    out: BTreeMap<Pc, Vec<Ty>>,
    f: mir::Func,
    /// The module tables the function references (its atoms).
    mm: mir::Module,
    blocks: BTreeMap<Pc, mir::Block>,
    preheaders: BTreeMap<Pc, mir::Block>,
    /// The int32 arithmetic built without a check, because only ToInt32 sees
    /// its result (`wrap_ok`): the op and its operands.
    wrapped: BTreeMap<Pc, (ArithOp, [mir::Value; 2])>,
    /// The entry types of every block entered so far this run.
    entry_types: BTreeMap<Pc, Vec<Ty>>,
    /// Edges to blocks not entered yet: a trampoline block per edge, with
    /// the frame's types there and the edge's source pc. Entering the
    /// block joins them into its entry types, then fills each trampoline
    /// with the conversions and the jump.
    pending: BTreeMap<Pc, Vec<(mir::Block, Vec<Ty>, Option<Pc>)>>,
    /// For each of those edges, the construction state that each slot's object
    /// was left in, if any (`ctor_hint`).
    pending_ctors: BTreeMap<Pc, Vec<Vec<Option<(u32, FieldSet, bool)>>>>,
    /// Whether a back edge brought types wider than its loop header's: the
    /// run is not the last.
    widen: bool,
    cur: mir::Block,
    /// Whether `cur` is open.
    live: bool,
    /// The frame: `this`, formals, locals, rval, then the operand stack.
    st: Vec<Slot>,
    /// The value standing for the elided arguments object at an apply
    /// forward site (`apply_forward`), if `Arguments` has run.
    args_placeholder: Option<mir::Value>,
    /// The locals the placeholder was stored into (the `arguments`
    /// binding, a `var a = arguments`: each written once,
    /// `compute_apply_fwd_pcs` / `compute_args_reads`); tracked by slot,
    /// since block params rename the value, and an onramp finds the real
    /// object there.
    args_locals: std::collections::BTreeSet<usize>,
    /// Values read from those locals onto the operand stack (renamed
    /// placeholders, or an onramp's real object): an exit before the op
    /// consuming one makes the object for it too.
    args_copies: std::collections::BTreeSet<mir::Value>,
    /// The op being built, its state before it, and its shared exit and
    /// throw blocks.
    pc: Pc,
    pre: Vec<Slot>,
    exit_blk: Option<mir::Block>,
    throw_blk: Option<mir::Block>,
    /// Call sites this run has inlined into (`MAX_INLINE_SITES`), and the
    /// callee instructions they spliced (`MAX_INLINE_TOTAL_INSTS`).
    inline_sites: u32,
    /// The context the last admitted site's callees were built in.
    admitted: InlineCtx,
    /// The `new.target` of the construct that is being built and the number of
    /// arguments of the call, for the next `admit`.
    new_target: Option<SuperAlloc>,
    argc: Option<u32>,
    /// This op's fence renamings of `Obj` values (`fence_params`), for
    /// `repush`.
    renames: Vec<(mir::Value, Slot)>,
    /// The pc after the op being built (`js_keep`'s exits).
    next_pc: Option<Pc>,
    /// Whether the op being built is a call whose result isn't used.
    result_unused: bool,
    /// The likely callees the next generic `call` gets (`attach_targets`).
    likely_targets: Vec<ScriptId>,
    /// Values read from a global by name, and the Math functions read off
    /// `Math` (`math_call`).
    gname_vals: BTreeMap<mir::Value, mir::entity::AtomId>,
    /// Values read by a path of data properties from a global: its binding row
    /// and the names.
    path_vals: BTreeMap<mir::Value, (u32, Vec<mir::entity::AtomId>)>,
    math_fns: BTreeMap<mir::Value, MathFn>,
    /// The names of properties whose reads gave a value.
    prop_vals: BTreeMap<mir::Value, mir::entity::AtomId>,
    /// The self-hosting intrinsics that `GetIntrinsic` ops pushed.
    intrinsic_vals: BTreeMap<mir::Value, mir::entity::AtomId>,
    /// The element op being built is at an `elem_poly_sites` site.
    ta_poly_site: bool,
    /// The `ThrowMsgKind` of the `CheckPrivateField` being built.
    private_check_kind: u32,
    /// The predicted type of the field the property store being built
    /// writes, for its TYPES maintenance (`field_mask` attachments).
    store_mask: Option<(Vec<(u32, TagSet)>, bool)>,
    /// Advisory classes (`hinted_site`): of values, and of the frame
    /// slots whose writes carry them.
    val_cls: BTreeMap<mir::Value, u32>,
    /// Literals of a stamped site under construction: the object (as
    /// `lit.new` made it) -> its row's layout key, for its `lit.init`s.
    lit_rows: BTreeMap<mir::Value, u32>,
    /// Boxed objects known to have been under construction for a layout
    /// (key, fields added, TYPES) when a fence demoted them from `Ctor`
    /// (§2.3), or as an inlined callee left them: a field add or a method
    /// call through one guards the construction state again
    /// (`guard.ctor`), and continues typed.
    ctor_hint: BTreeMap<mir::Value, (u32, FieldSet, bool)>,
    /// Raw objects already held boxed (a receiver a guard refined): their
    /// boxed value, for `boxed` to reuse rather than box again.
    boxed_as: BTreeMap<mir::Value, mir::Value>,
    /// Each constructed layout's fields and claims, registered in the
    /// module (`ctor_layout`); `None` where the table cannot hold them.
    ctor_layouts: BTreeMap<u32, Option<std::rc::Rc<Vec<(mir::entity::AtomId, MType)>>>>,
    /// The state `this` (a `Ctor`) is in at every return seen so far
    /// (`Callee::this_out`): `None` before the first, `Some(None)` once
    /// two disagree or one is anything else.
    this_out: Option<Option<(u32, FieldSet, bool)>>,
    slot_cls: BTreeMap<usize, u32>,
    /// Values that are the frame's `this` (`FunctionThis`'s results),
    /// and the frame slots a write carries that to (`.this`).
    this_vals: std::collections::BTreeSet<mir::Value>,
    this_slots: std::collections::BTreeSet<usize>,
}

impl<'s, 'a> Run<'s, 'a> {
    fn new(
        s: &'s Shape<'a>,
        table: &'s BTreeMap<Pc, Vec<Ty>>,
        hoist: &'s BTreeMap<(Pc, usize), Ty>,
    ) -> Run<'s, 'a> {
        let frame = FrameShape {
            formals: s.nargs,
            locals: s.nlocals,
            depths: BTreeMap::new(),
            elided_args: Default::default(),
        };
        let mut f = mir::Func::new(s.sid, frame);
        let cur = f.add_block();
        Run {
            s,
            table,
            hoist,
            hoist_req: BTreeMap::new(),
            hoist_miss: BTreeSet::new(),
            in_read: BTreeMap::new(),
            entry_end: None,
            out: BTreeMap::new(),
            f,
            mm: mir::Module {
                ..mir::Module::default()
            },
            blocks: BTreeMap::new(),
            preheaders: BTreeMap::new(),
            wrapped: BTreeMap::new(),
            entry_types: BTreeMap::new(),
            pending: BTreeMap::new(),
            pending_ctors: BTreeMap::new(),
            widen: false,
            cur,
            live: true,
            st: vec![],
            args_placeholder: None,
            args_locals: std::collections::BTreeSet::new(),
            args_copies: std::collections::BTreeSet::new(),
            pc: Pc::new(0),
            pre: vec![],
            exit_blk: None,
            throw_blk: None,
            renames: vec![],
            next_pc: None,
            result_unused: false,
            likely_targets: vec![],
            gname_vals: BTreeMap::new(),
            path_vals: BTreeMap::new(),
            math_fns: BTreeMap::new(),
            ta_poly_site: false,
            private_check_kind: 0,
            store_mask: None,
            val_cls: BTreeMap::new(),
            prop_vals: BTreeMap::new(),
            intrinsic_vals: BTreeMap::new(),
            lit_rows: BTreeMap::new(),
            ctor_hint: BTreeMap::new(),
            boxed_as: BTreeMap::new(),
            ctor_layouts: BTreeMap::new(),
            this_out: None,
            slot_cls: BTreeMap::new(),
            this_vals: Default::default(),
            this_slots: Default::default(),
            inline_sites: 0,
            admitted: InlineCtx::ROOT,
            new_target: None,
            argc: None,
        }
    }

    fn finish(mut self) -> mir::Func {
        // Drop blocks nothing reaches (a run creates a block for every
        // leader with an entry type, and some are only reached from blocks
        // that turned out dead).
        let mut seen = std::collections::BTreeSet::new();
        let mut work: Vec<mir::Block> = self.f.roots.iter().map(|r| r.block).collect();
        while let Some(b) = work.pop() {
            if seen.insert(b) {
                work.extend(self.f.succs(b));
            }
        }
        self.f.layout.retain(|b| seen.contains(b));
        self.f.loops.retain(|l| seen.contains(&l.header));
        self.f
    }

    // --- emission ------------------------------------------------------------

    fn inst(&mut self, op: Opcode, args: Vec<mir::Value>, result: Option<MType>) -> mir::Value {
        self.retain_locals(&op);
        let tys: Vec<MType> = result.into_iter().collect();
        let (_, rs) = self.f.add_inst(self.cur, op, args, &tys, vec![]);
        rs.first()
            .copied()
            .unwrap_or_else(|| mir::Value::from_u32(0))
    }

    fn term(&mut self, op: Opcode, args: Vec<mir::Value>, mut succs: Vec<Edge>) {
        self.retain_locals(&op);
        self.fence_params(&op, &args, &mut succs);
        let (inst, _) = self.f.add_inst(self.cur, op, args, &[], succs);
        self.attach_targets(inst);
        self.live = false;
    }

    /// Give a generic `call` the site's likely callees (`likely_targets`),
    /// for its lowering's direct arms.
    fn attach_targets(&mut self, inst: mir::Inst) {
        if let Some((classes, complete)) = self.store_mask.clone() {
            if matches!(self.f.insts[inst].op, Opcode::StoreField(_) | Opcode::JsSetProp(..) | Opcode::SetPropData(_)) {
                let a = self.f.attachments.push(mir::func::Attachment {
                    site: Some(self.site(self.pc)),
                    field_types: classes.iter().map(|&(k, t)| (k, mir::func::encode_tags(t))).collect(),
                    field_types_complete: complete,
                    ..Default::default()
                });
                self.f.insts[inst].attach = Some(a);
                return;
            }
        }
        if self.ta_poly_site && matches!(self.f.insts[inst].op, Opcode::JsGetElem | Opcode::GetElemData | Opcode::JsSetElem(..) | Opcode::SetElemData) {
            let a = self.f.attachments.push(mir::func::Attachment {
                site: Some(self.site(self.pc)),
                ta_poly: true,
                ..Default::default()
            });
            self.f.insts[inst].attach = Some(a);
            return;
        }
        if self.f.insts[inst].op == Opcode::Prim(mir::ops::PrimOp::Add)
            && self.s.ctx.facts.concat_sites.contains(&self.site(self.pc))
        {
            let a = self.f.attachments.push(mir::func::Attachment {
                site: Some(self.site(self.pc)),
                concat: true,
                ..Default::default()
            });
            self.f.insts[inst].attach = Some(a);
            return;
        }
        if self.f.insts[inst].op != Opcode::Call || (self.likely_targets.is_empty() && !self.result_unused) {
            return;
        }
        let targets = std::mem::take(&mut self.likely_targets);
        let a = self.f.attachments.push(mir::func::Attachment {
            site: Some(self.site(self.pc)),
            ic_cell: None,
            call_cell: None,
            slot: None,
            field_types: vec![],
            field_types_complete: false,
            targets,
            ta_poly: false,
            concat: false,
            result_unused: self.result_unused,
        });
        self.f.insts[inst].attach = Some(a);
    }

    /// A terminator that may change what an `Obj` slot proves (a call, a
    /// generic op: it kills layout claims on an edge the build continues
    /// on) weakens each such slot's value to `obj` first, in the current
    /// block (§5's fence rule), and the slot continues as `ObjHint`.
    /// Operands the op popped are renamed the same way (`repush`). Throw
    /// exits need nothing: they only box.
    fn fence_params(&mut self, op: &Opcode, args: &[mir::Value], succs: &mut [Edge]) {
        let _ = succs;
        let tys: Vec<MType> = args.iter().map(|&v| self.f.ty(v)).collect();
        let fx = mir::ops::effects(op, &tys, &self.mm);
        if !matches!(
            op.kill_site(&fx),
            mir::ops::KillSite::OkEdge | mir::ops::KillSite::DirtyEdge
        ) {
            return;
        }
        let mut done: Vec<(mir::Value, Slot)> = vec![];
        let olds: Vec<Slot> = self.st.iter().chain(&self.pre).copied().collect();
        for x in olds {
            if !matches!(x.ty, Ty::Obj(..) | Ty::Ctor(..))
                || !fx.kill.matches(&x.ty.mir())
                || done.iter().any(|&(v, _)| v == x.v)
            {
                continue;
            }
            let y = self.demote(x);
            done.push((x.v, y));
        }
        if done.is_empty() {
            return;
        }
        for (v, y) in done {
            for x in self.st.iter_mut().chain(self.pre.iter_mut()).filter(|x| x.v == v) {
                *x = y;
            }
            self.renames.push((v, y));
        }
        // An exit at this op's pc made before the fence may be reached
        // after it: the next one is made from the renamed state.
        self.exit_blk = None;
    }

    /// Push `x`, an operand this op popped, back: as its fence renamed it,
    /// if one did (`fence_params`).
    /// `recv.length` as a typed op (§7 `length.{string,array}`), pushing
    /// the int32 it is: a proven string's length word; for a receiver the
    /// builder has evidence is an array (a native object its element
    /// accesses guarded, an array layout's value class, or a site that only
    /// sees arrays), its elements
    /// header's, guarded to an array and to int32 (a miss exits). False,
    /// with nothing emitted, for anything else (the generic read, whose
    /// lowering tests the same cases at run time).
    fn length_op(&mut self, pc: Pc, recv: Slot) -> bool {
        if let Ty::Val(t) = recv.ty {
            if t.is_nonempty_subset_of(TagSet::STRING) {
                let s = self.inst(Opcode::Unbox(UnboxKind::Str), vec![recv.v], Some(MType::STR_TOP));
                let n = self.inst(Opcode::LengthString, vec![s], Some(MType::i32_range(0, (1 << 30) - 2)));
                self.push(n, Ty::I32);
                return true;
            }
        }
        let evidence = recv.ty == Ty::Native
            || self.s.ctx.facts.array_recv_sites.contains(&self.site(pc));
        if !LENGTH_ARRAY || !evidence || !TagSet::OBJECT.subset_of(recv.ty.tags()) {
            return false;
        }
        let o = match recv.ty {
            Ty::Native | Ty::Obj(..) | Ty::ObjHint(_) | Ty::Ctor(..) => recv.v,
            Ty::Val(_) => self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![recv.v], MType::OBJ_TOP),
            _ => return false,
        };
        let arr = MType::Obj(ObjInfo::kind(ObjKind::Array));
        let o = self.guard(Opcode::GuardKind(ObjKind::Array), vec![o], arr);
        let len = self.inst(Opcode::LengthArray, vec![o], Some(MType::int_range(0, u32::MAX.into())));
        let n = self.guard(Opcode::IntToI32, vec![len], MType::i32_range(0, i64::from(i32::MAX)));
        self.push(n, Ty::I32);
        true
    }

    /// The module's binding for syntactic global `name` (row `slot`),
    /// declared on first use.
    fn binding(&mut self, name: mir::entity::AtomId, slot: u32) -> mir::entity::BindingId {
        if let Some((b, _)) = self.mm.bindings.iter().find(|(_, d)| d.slot == slot) {
            return b;
        }
        // A predicted function (`gname_fns`): its script's address is what
        // the runtime's arm compares, and what a guard on it would.
        let pred = self.s.ctx.binding_preds.get(&slot).filter(|_| PREDICTED_GNAMES).map(|&(k, addr)| {
            self.mm.script_addrs.insert(k, addr);
            k
        });
        self.mm.bindings.push(mir::module::BindingDef {
            name,
            claim: MType::VAL_TOP,
            slot,
            lexical: self.s.ctx.lexical_gnames.contains(&slot),
            pred,
        })
    }

    /// The constant `v` is, if it is an `i32` constant.
    fn const_i32_of(&self, v: mir::Value) -> Option<i32> {
        match self.f.values[v].def {
            mir::func::ValueDef::Result(i, _) => match self.f.insts[i].op {
                Opcode::ConstI32(n) => Some(n),
                _ => None,
            },
            _ => None,
        }
    }

    fn repush(&mut self, x: Slot) {
        self.st.push(self.renamed(x));
    }

    /// The slot that replaced `x` in this op, or `x`. An op can replace a slot
    /// more than once: a guard of `this` and then the add of a field.
    fn renamed(&self, mut x: Slot) -> Slot {
        let mut later = &self.renames[..];
        while let Some(i) = later.iter().rposition(|(v, _)| *v == x.v) {
            x = later[i].1;
            later = &later[i + 1..];
        }
        x
    }

    /// `x`, as `ObjHint` if it is an `Obj`; boxed if it is a `Ctor` (an
    /// object under construction that a fence may have reached: its state
    /// is unknown, and a published-layout hint would be wrong).
    fn demote(&mut self, x: Slot) -> Slot {
        match x.ty {
            Ty::Obj(k, ..) => Slot {
                v: self.weaken(x.v, MType::OBJ_TOP),
                ty: Ty::ObjHint(k),
            },
            Ty::Ctor(k, n, t) => {
                let v = self.boxed(x);
                self.ctor_hint.insert(v, (k, n, t));
                Slot {
                    v,
                    ty: Ty::Val(TagSet::OBJECT),
                }
            }
            _ => x,
        }
    }

    /// The inlining admission (with its per-target rules): which of `sids` the site at `self.pc` inlines,
    /// each built by `build` where the site puts it, in order; `None` for
    /// none. Counts the site, and the sites its callees splice, against
    /// this function's budget.
    ///
    /// `builtin`: the target is a self-hosted array function
    /// (`array_builtin`). These are larger than the cap for other callees, and
    /// all have a loop.
    fn admit(
        &mut self,
        sids: &[ScriptId],
        construct: bool,
        builtin: bool,
        build: &dyn Fn(&Shape<'a>, ScriptId, InlineCtx) -> Option<std::rc::Rc<super::inline::Callee>>,
    ) -> Option<Vec<(ScriptId, std::rc::Rc<super::inline::Callee>)>> {
        use crate::bytecode::TryNoteKind;
        let s = self.s;
        let pc = self.pc;
        let ictx = s.ictx;
        let (new_target, argc) = (self.new_target.take(), self.argc.take());
        if sids.is_empty() {
            return None;
        }
        let local_nest = u32::try_from(s.loops.iter().filter(|(&h, &e)| h <= pc && pc < e).count()).unwrap();
        let root_in_loop = ictx.root_in_loop.unwrap_or(local_nest > 0);
        let max_depth = if root_in_loop { MAX_INLINE_DEPTH_LOOP } else { MAX_INLINE_DEPTH };
        if ictx.depth >= max_depth {
            return None;
        }
        let script = s.script;
        // The rule (no splicing into a function that uses `arguments`,
        // mapped formals or actuals), except where `arguments` only feeds
        // `T.apply(this, arguments)` forwards (`apply_fwd`, never made):
        // the frame's actuals are read in place, whatever is spliced.
        let needs_args_obj = (crate::wasm::translate::uses_arguments(script) && s.apply_fwd.is_none())
            || (script.has_mapped_args && script.nargs > 0)
            // A self-hosted function only reads single actuals, in place too.
            || (crate::wasm::translate::uses_actual_args(script) && !s.self_hosted() && s.elided_rest.is_none());
        if needs_args_obj || self.inline_sites >= ictx.budget {
            return None;
        }
        let bytes = |k: ScriptId| match s.ctx.source.object(crate::source::SourceObjectId::new(k.get())) {
            crate::source::SourceObject::Script(ks) => Some(ks),
            _ => None,
        };
        let n = self.f.insts.len();
        if n >= SPLICE_FUEL_INSTS {
            let small = sids.iter().all(|&k| bytes(k).is_some_and(|ks| ks.bytecode.len() <= SMALL_SPLICE_BC));
            if !small || n >= SMALL_SPLICE_FUEL_INSTS {
                return None;
            }
        }
        if sids.len() > MAX_INLINE_TARGETS {
            return None;
        }
        let cap = match (sids.len(), root_in_loop) {
            _ if builtin => super::INLINE_MAX_BYTECODE,
            (1, true) => 200,
            (1, false) => 150,
            _ => crate::constants::MAX_INLINE_POLY_BYTES,
        };
        let nest = ictx.outer_nest + local_nest;
        let allow_callee_loops = nest == 0 || (builtin && nest <= MAX_BUILTIN_NEST);
        let picked: Vec<ScriptId> = sids
            .iter()
            .copied()
            .filter(|&k| {
                let Some(ks) = bytes(k) else { return false };
                !ks.bytecode.is_empty()
                    && ks.bytecode.len() <= cap
                    // A call of a class constructor throws.
                    && (construct || !ks.is_class_ctor)
                    && crate::wasm::regexp_builtin_kind(s.ctx.source, k).is_none()
                    && !s.ctx.known.never_ran(k)
                    && (allow_callee_loops || !ks.try_notes.iter().any(|t| t.kind == TryNoteKind::Loop))
            })
            .collect();
        if picked.is_empty() {
            return None;
        }
        if construct {
            if picked.len() != 1 {
                return None;
            }
            let room = crate::constants::CONSTRUCT_CLOSURE_CAP;
            let est = crate::wasm::mir::inline::splice_closure_cost(s.ctx, picked[0], max_depth - ictx.depth, room, Some(self.site(pc)));
            if est > room {
                return None;
            }
        }
        // Depth-first: each target is a spliced segment, and may splice
        // what the budget has left once it and the segments before it
        // count.
        let mut used = self.inline_sites;
        let mut out = vec![];
        let mut admitted = None;
        for k in picked {
            let site = self.site(pc);
            let per_entry = bytes(k).is_some_and(layout::reads_actuals)
                && s.ctx.facts.apply_targets_in.keys().any(|&(e, a)| e == site && a.script == k);
            let at = InlineCtx {
                depth: ictx.depth + 1,
                budget: ictx.budget.saturating_sub(used + 1),
                root_in_loop: Some(root_in_loop),
                outer_nest: nest,
                entry: per_entry.then_some(site),
                new_target: new_target.filter(|_| construct && bytes(k).is_some_and(|ks| ks.is_derived_class_ctor())),
                argc: argc.filter(|_| bytes(k).is_some_and(layout::reads_actuals)),
            };
            if let Some(c) = build(s, k, at) {
                // A class has an initializer call per field, each small.
                used += u32::from(!s.ctx.facts.init_calls.contains_key(&site)) + c.sites;
                admitted.get_or_insert(at);
                out.push((k, c));
            }
        }
        if out.is_empty() {
            return None;
        }
        self.admitted = admitted.unwrap();
        self.inline_sites = used;
        Some(out)
    }

    /// A call of a self-hosting intrinsic that needs no call for the usual
    /// operands. For others it exits. An intrinsic is a constant of the realm that
    /// user code can't replace, so the callee needs no guard.
    fn intrinsic_call(&mut self, argc: usize) -> bool {
        let n = self.st.len();
        let Some(&a) = self.intrinsic_vals.get(&self.st[n - argc - 2].v) else {
            return false;
        };
        let is = |s: &str| self.mm.atoms[a].chars().iter().copied().eq(s.encode_utf16());
        if argc == 2 && (is("GetNextMapEntryForIterator") || is("GetNextSetEntryForIterator")) {
            if let Some(reads) = layout::entry_reads(self.s.script, self.pc) {
                let map = is("GetNextMapEntryForIterator");
                self.table_next(map, reads);
                return true;
            }
        }
        let number = |x: &Slot| x.ty.num().is_some();
        if argc == 1 && is("ToInteger") {
            let x = self.st[n - 1];
            self.st.truncate(n - 3);
            if x.ty == Ty::I32 {
                self.st.push(x);
            } else {
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::ToInteger), vec![v], MType::val(TagSet::NUMBER));
                self.push(r, Ty::Val(TagSet::NUMBER));
            }
            return true;
        }
        if argc == 2 && (is("std_Math_min") || is("std_Math_max")) && self.st[n - 2..].iter().all(number) {
            let m = if is("std_Math_min") { MathFn::Min } else { MathFn::Max };
            let args = self.st.split_off(n - 2).into_iter().map(|x| self.as_f64(x)).collect();
            self.st.truncate(n - 4);
            let r = self.inst(Opcode::Math(m), args, Some(MType::F64_TOP));
            self.push(r, Ty::F64);
            return true;
        }
        if argc == 3 && is("SubstringKernel") && self.st[n - 2..].iter().all(|x| x.ty == Ty::I32) {
            let args = self.st.split_off(n - 3).into_iter().map(|x| self.boxed(x)).collect();
            self.st.truncate(n - 5);
            let r = self.js(Opcode::JsRt(RtOp::Substring), args, MType::val(TagSet::STRING));
            self.push(r, Ty::Val(TagSet::STRING));
            return true;
        }
        if NATIVE_INTRINSICS.iter().any(|s| is(s)) {
            let vals = self.st.split_off(n - argc - 2);
            let vals = vals.into_iter().map(|x| self.boxed(x)).collect();
            let r = self.js(Opcode::CallIntrinsic, vals, MType::VAL_TOP);
            self.push(r, Ty::Val(TagSet::ALL));
            return true;
        }
        if argc != 1 {
            return false;
        }
        let x = self.st[n - 1];
        let out = if is("IsCallable") && matches!(x.ty, Ty::Fn(_)) {
            Slot {
                v: self.inst(Opcode::ConstBool(true), vec![], Some(MType::Bool)),
                ty: Ty::Bool,
            }
        } else if is("ToObject") {
            // Not a proxy, so that loops can address the elements.
            if matches!(x.ty, Ty::Val(_)) {
                let v = self.boxed(x);
                let o = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![v], MType::OBJ_TOP);
                Slot {
                    v: self.guard(Opcode::GuardKind(ObjKind::Native), vec![o], Ty::Native.mir()),
                    ty: Ty::Native,
                }
            } else if x.ty.tags().is_nonempty_subset_of(TagSet::OBJECT) {
                x
            } else {
                return false;
            }
        } else if is("ToLength") {
            // A non-negative int32 is its own length.
            let v = if x.ty == Ty::I32 {
                x.v
            } else {
                let b = self.boxed(x);
                self.guard(Opcode::GuardUnbox(UnboxKind::I32), vec![b], MType::I32_TOP)
            };
            let zero = self.const_i32(0);
            let ok = self.inst(Opcode::Cmp(NumRepr::I32, Cc::Ge), vec![v, zero], Some(MType::Bool));
            let (cont, exit) = (self.new_block(), self.exit_block(false));
            self.term(Opcode::Br, vec![ok], vec![Self::goto(cont), Self::goto(exit)]);
            self.at(cont);
            Slot { v, ty: Ty::I32 }
        } else {
            return false;
        };
        self.st.truncate(n - 3);
        self.st.push(out);
        true
    }

    /// The self-hosted `Array.prototype` function that `callee`, read from a
    /// property, is if the property's object is an array, or that of `Map` or
    /// `Set` if the analysis saw one here. It is only a prediction: an inlined
    /// callee is guarded.
    fn array_builtin(&self, callee: mir::Value) -> Option<ScriptId> {
        let name = String::from_utf16(self.mm.atoms[*self.prop_vals.get(&callee)?].chars()).ok()?;
        let class = match self.s.ctx.facts.coll_callback_sites.get(&self.site(self.pc)) {
            Some(true) => "Map.prototype.",
            Some(false) => "Set.prototype.",
            None => "Array.prototype.",
        };
        let of = |path: &str| path.strip_prefix(class) == Some(name.as_str());
        let (id, _) = self.s.ctx.source.selfhosted.iter().find(|(_, path)| of(path))?;
        Some(ScriptId::new(id.id()))
    }

    /// At a layout constructor's return, the first stamp of its completed
    /// `this`, also in an inlined copy. Does nothing unless `this` is still
    /// under construction, as in a call without `new`. The `this` of a derived
    /// constructor is its `result`.
    fn ctor_stamp(&mut self, result: Slot) {
        let Some(si) = self.s.ctx.stamp_ctors_in.get(&self.s.sid) else {
            return;
        };
        let this = if self.s.derived { result } else { self.st[0] };
        // Published on this path (`publish_layout`): nothing to stamp.
        if matches!(this.ty, Ty::Obj(r, _, true) if r == KeyRange::one(crate::ids::LayoutKey::new(si.layout_id))) {
            return;
        }
        let op = Opcode::CtorStamp(
            si.layout_id,
            u32::try_from(si.fields.len()).unwrap(),
            crate::wasm::mir::stamp::typed_keep_bits(self.s.ctx, si),
        );
        let t = self.boxed(this);
        self.inst(op, vec![t], None);
    }

    /// `publish_layout` at its earliest point (MIR.md §2.3): before a call
    /// made while `this` may be under construction (`ctor_publish`), the
    /// stamp of each constructor whose early key it carries, once all of
    /// that constructor's fields are there. A method it calls on itself
    /// then finds a published object (its entry guard passes, and its
    /// stores keep TYPES), where it would otherwise exit to baseline and
    /// leave the object published without TYPES for good.
    fn publish_this(&mut self) {
        let ctx = self.s.ctx;
        let Some(ctors) = ctx.facts.ctor_publish.get(&self.s.sid).filter(|_| !self.s.derived) else {
            return;
        };
        let Some(&x) = self.st.first() else { return };
        if matches!(x.ty, Ty::Dead | Ty::Obj(..) | Ty::ObjHint(..) | Ty::Ctor(..)) {
            return;
        }
        let t = self.boxed(x);
        for c in ctors {
            let Some(si) = ctx.stamp_ctors_in.get(c) else { continue };
            self.forget_complete(si.layout_id, u32::try_from(si.fields.len()).unwrap());
            let op = Opcode::CtorPublish(
                si.layout_id,
                u32::try_from(si.fields.len()).unwrap(),
                crate::wasm::mir::stamp::typed_keep_bits(self.s.ctx, si),
            );
            self.inst(op, vec![t], None);
        }
    }

    /// Before a stamp of `this`: what is known of objects under construction for
    /// layout `key` that have all its `n` fields no longer holds after it. Another
    /// slot, such as a local with a copy of `this`, can hold the same object as a
    /// value with such a type.
    fn forget_complete(&mut self, key: u32, n: u32) {
        let complete = FieldSet::prefix(n);
        self.demote_slots(|_, x| matches!(x.ty, Ty::Ctor(k, fields, _) if k == key && fields == complete));
        let stamped = self.ctor_hint.iter().filter(|(_, h)| h.0 == key && h.1 == complete);
        for v in stamped.map(|(&v, _)| v).collect::<Vec<_>>() {
            self.ctor_hint.remove(&v);
            self.val_cls.insert(v, key);
        }
    }

    /// At an init delegate's or a fill script's return, the two-phase
    /// restamp of `this` or the named formal (`deleg_restamps_in`,
    /// `arg_restamps_in`); an inlined copy's returns restamp its own.
    fn return_restamps(&mut self) {
        let ctx = self.s.ctx;
        let sid = self.s.sid;
        if let Some(si) = ctx.deleg_restamps_in.get(&sid) {
            if self.st[0].ty != Ty::Dead {
                let t = self.boxed(self.st[0]);
                self.restamp(si, t);
            }
        }
        if let Some((formal, si)) = ctx.arg_restamps_in.get(&sid) {
            if let Some(v) = self.formal_now(*formal) {
                self.restamp(si, v);
            }
        }
    }

    /// After the last add of a post-construction fill sequence
    /// (`local_restamps_in`), the restamp of the named local or formal.
    fn local_restamp(&mut self, pc: Pc) {
        let Some((local, si)) = self.s.ctx.local_restamps_in.get(&self.site(pc)) else {
            return;
        };
        self.demote_slots(|b, x| b.may_outgrow(x.ty));
        let v = if local & crate::facts::RESTAMP_FORMAL != 0 {
            self.formal_now(local & !crate::facts::RESTAMP_FORMAL)
        } else {
            let x = self.st[self.local_ix(*local)];
            (x.ty != Ty::Dead).then(|| self.boxed(x))
        };
        if let Some(v) = v {
            self.restamp(si, v);
        }
    }

    /// Formal `n`'s current value, boxed; `None` if dead here (nothing
    /// reads it, so nothing reads the object through it).
    fn formal_now(&mut self, n: u32) -> Option<mir::Value> {
        if n >= self.s.nargs {
            return None;
        }
        if self.mapped() {
            return Some(self.inst(Opcode::ArgsMapped(n), vec![], Some(MType::VAL_TOP)));
        }
        let x = self.st[self.arg_ix(n)];
        (x.ty != Ty::Dead).then(|| self.boxed(x))
    }

    fn restamp(&mut self, si: &StampCtorIn, v: mir::Value) {
        let Some(r) = crate::wasm::mir::stamp::typed_restamp_args(self.s.ctx, si) else {
            return;
        };
        let i = u32::try_from(self.mm.restamps.len()).unwrap();
        self.mm.restamps.push(r);
        self.inst(Opcode::Restamp(i), vec![v], None);
    }

    /// Whether atom `a` is `s`.
    fn atom_is(&self, a: mir::entity::AtomId, s: &str) -> bool {
        self.mm.atoms[a].chars().iter().copied().eq(s.encode_utf16())
    }

    /// `Math.<fn>(args)` of a function with a typed op (`math_fns`), with
    /// `argc` its arity: the callee checked to be the pristine native, the
    /// arguments to be numbers (exiting at the call on a miss: the site
    /// runs in baseline then), and the op on raw f64s, whose result is a
    /// raw f64 rather than a boxed value to guard. False if not such a
    /// call (nothing emitted).
    fn math_call(&mut self, argc: usize) -> bool {
        let n = self.st.len();
        let Some(&m) = self.math_fns.get(&self.st[n - argc - 2].v) else {
            return false;
        };
        if !MATH_CALLS || argc != m.arity() {
            return false;
        }
        let operands: Vec<Slot> = self.st.drain(n - argc - 2..).collect();
        let callee = self.boxed(operands[0]);
        let name = format!("Math.{}", math_fn_name(m));
        let found = self.mm.natives.iter().find(|(_, d)| d.name == name).map(|(id, _)| id);
        let nid = match found {
            Some(id) => id,
            None => self.mm.natives.push(mir::module::NativeDef { name }),
        };
        self.guard(
            Opcode::CheckNative(nid),
            vec![callee],
            MType::Fact(mir::types::FactKind::NativeIntact(nid)),
        );
        let mut args = vec![];
        for x in &operands[2..] {
            let f = if x.ty.num().is_some() {
                self.as_f64(*x)
            } else {
                let b = self.boxed(*x);
                self.guard(Opcode::GuardUnbox(UnboxKind::F64Num), vec![b], MType::F64_TOP)
            };
            args.push(f);
        }
        let r = self.inst(Opcode::Math(m), args, Some(MType::F64_TOP));
        self.push(r, Ty::F64);
        true
    }

    /// Whether the script's formals are its mapped `arguments` object's.
    fn mapped(&self) -> bool {
        self.s.script.has_mapped_args && self.s.nargs > 0
    }

    /// Every `Obj` slot, as `ObjHint`: in the state and in this op's
    /// pre-state (which its exits are made from; exits made before are
    /// dropped, an inlined callee's reaching its caller's through
    /// `exit.inline`), for `repush` too.
    fn demote_objs(&mut self) {
        let mut done: Vec<(mir::Value, Slot)> = vec![];
        let olds: Vec<Slot> = self.st.iter().chain(&self.pre).copied().collect();
        for x in olds {
            if !matches!(x.ty, Ty::Obj(..) | Ty::Ctor(..)) || done.iter().any(|&(v, _)| v == x.v) {
                continue;
            }
            let y = self.demote(x);
            done.push((x.v, y));
        }
        if done.is_empty() {
            return;
        }
        for (v, y) in done {
            for x in self.st.iter_mut().chain(self.pre.iter_mut()).filter(|x| x.v == v) {
                *x = y;
            }
            self.renames.push((v, y));
        }
        self.exit_blk = None;
        self.throw_blk = None;
    }

    /// Before a diamond one of whose arms is a generic op (`js`), with
    /// `results` values on top at the next pc: the slots that op's fence
    /// would demote on its own arm, demoted here for every arm, so the arms
    /// meet with one state (a fence on one arm alone renames its slots
    /// there, and a use after the join is then not dominated by the new
    /// name). These are the slots of `demote_unstable`, and all `Obj` slots if the
    /// arm can't keep them (no dirty exit).
    fn demote_for_generic_arm(&mut self, results: usize) {
        if self.keepable(results) {
            self.demote_unstable();
        } else {
            self.demote_objs();
        }
    }

    /// As `demote_for_generic_arm`, for an op that pops `v` and pushes it
    /// back (a store): `v` too, as it is demoted.
    fn demote_value_for_generic_arm(&mut self, v: Slot) -> Slot {
        self.demote_for_generic_arm(1);
        if !self.keepable(1) || matches!(v.ty, Ty::Ctor(..)) {
            self.demote(v)
        } else {
            v
        }
    }

    /// Every `Ctor` slot (an object under construction), as a boxed
    /// object, in the state and in this op's pre-state
    /// (`demote_for_generic_arm`).
    fn demote_ctors(&mut self) {
        self.demote_slots(|_, x| matches!(x.ty, Ty::Ctor(..)));
    }

    /// Before an op that can run a script: `demote_ctors`, and each object that
    /// the script may restamp to a layout its claim excludes, as a boxed object.
    fn demote_unstable(&mut self) {
        self.demote_slots(|b, x| matches!(x.ty, Ty::Ctor(..)) || b.may_outgrow(x.ty));
    }

    fn may_outgrow(&self, ty: Ty) -> bool {
        let Ty::Obj(keys, ..) = ty else { return false };
        let admits = |k: u32| keys.contains(&KeyRange::one(crate::ids::LayoutKey::new(k)));
        self.s.ctx.restamp_keys_in.iter().any(|&(from, to)| admits(from) && !admits(to))
    }

    fn demote_slots(&mut self, stale: impl Fn(&Self, Slot) -> bool) {
        let mut done: Vec<(mir::Value, Slot)> = vec![];
        let olds: Vec<Slot> = self.st.iter().chain(&self.pre).copied().collect();
        for x in olds {
            if !stale(self, x) || done.iter().any(|&(v, _)| v == x.v) {
                continue;
            }
            let y = match x.ty {
                Ty::Obj(..) => Slot { v: self.boxed(x), ty: Ty::Val(TagSet::OBJECT) },
                _ => self.demote(x),
            };
            done.push((x.v, y));
        }
        if done.is_empty() {
            return;
        }
        for (v, y) in done {
            for x in self.st.iter_mut().chain(self.pre.iter_mut()).filter(|x| x.v == v) {
                *x = y;
            }
            self.renames.push((v, y));
        }
        self.exit_blk = None;
        self.throw_blk = None;
    }

    fn goto(block: mir::Block) -> Edge {
        Edge {
            block,
            args: vec![],
        }
    }

    fn new_block(&mut self) -> mir::Block {
        self.f.add_block()
    }

    /// Continue in `b` (opened by the caller's terminator).
    fn at(&mut self, b: mir::Block) {
        self.cur = b;
        self.live = true;
    }

    /// Before an op that may GC: write each managed local (formal, local,
    /// rval) to the frame, where the GC sees it. A local's value then stays
    /// alive until the local is overwritten, as in baseline, whose frame
    /// holds it (a `WeakMap` key held only by a dead local must survive);
    /// MIR otherwise roots only what is live. Emitted before every such op:
    /// the lowering writes them only where the op can GC (a slow path, or
    /// the call), and drops a store of what the frame holds on the path.
    fn retain_locals(&mut self, op: &Opcode) {
        use mir::ops::SuccRole;
        let may_gc = op.roles().iter().any(|r| matches!(r, SuccRole::Err | SuccRole::OkDirty));
        if may_gc {
            self.retain_all();
        }
    }

    /// `retain_locals` unconditionally: before an inlined callee, whose
    /// GC points are its own ops.
    fn retain_all(&mut self) {
        for ix in 1..self.frame_len().min(self.st.len()) {
            let x = self.st[ix];
            let managed = matches!(
                x.ty,
                Ty::Val(_) | Ty::Fn(_) | Ty::Obj(..) | Ty::ObjHint(_) | Ty::Ctor(..) | Ty::Native | Ty::Ta(_)
            );
            // The frame has an actual where the elided array would be.
            let elided = self.s.elided_rest.is_some_and(|n| ix == self.arg_ix(n));
            if !managed || elided {
                continue;
            }
            self.f.add_inst(self.cur, Opcode::FrameStore(u32::try_from(ix).unwrap()), vec![x.v], &[], vec![]);
        }
    }

    fn const_val(&mut self, c: ConstVal) -> mir::Value {
        let t = mir::ops::const_val_type(c);
        self.inst(Opcode::ConstVal(c), vec![], Some(t))
    }

    fn const_i32(&mut self, n: i32) -> mir::Value {
        let t = MType::i32_range(n.into(), n.into());
        self.inst(Opcode::ConstI32(n), vec![], Some(t))
    }

    fn const_f64(&mut self, x: f64) -> mir::Value {
        let t = MType::F64(mir::types::NumInfo::exact(x));
        self.inst(Opcode::ConstF64(x.to_bits()), vec![], Some(t))
    }

    fn weaken(&mut self, v: mir::Value, t: MType) -> mir::Value {
        if self.f.ty(v) == t {
            return v;
        }
        self.inst(Opcode::Weaken, vec![v], Some(t))
    }

    /// `x` as a boxed value, of type `Val(x.ty.tags())`.
    fn boxed(&mut self, x: Slot) -> mir::Value {
        if let Some(&b) = self.boxed_as.get(&x.v) {
            return b;
        }
        let v = match x.ty {
            Ty::Val(_) | Ty::Fn(_) | Ty::PrivateKey(_) => return x.v,
            _ => {
                let t = mir::ops::box_type(&self.f.ty(x.v)).expect("raw values box");
                self.inst(Opcode::Box, vec![x.v], Some(t))
            }
        };
        self.weaken(v, MType::val(x.ty.tags()))
    }

    /// `x` boxed as an operand of an op that takes a number of either tag: a
    /// raw double keeps the double tag, which is cheaper than testing whether
    /// it is an int32.
    fn boxed_any_num(&mut self, x: Slot) -> mir::Value {
        if x.ty != Ty::F64 || self.boxed_as.contains_key(&x.v) {
            return self.boxed(x);
        }
        let t = mir::ops::signature(&Opcode::BoxDouble, &[self.f.ty(x.v)], &self.mm).expect("doubles box").results[0];
        let v = self.inst(Opcode::BoxDouble, vec![x.v], Some(t));
        self.weaken(v, MType::val(TagSet::DOUBLE))
    }

    /// `x` boxed for a field with the claim `ctags`, and its tags. If the
    /// claim admits doubles, so does every typed read of the field, and a raw
    /// double keeps the double tag.
    fn boxed_for_field(&mut self, x: Slot, ctags: TagSet) -> (mir::Value, TagSet) {
        if ctags != TagSet::ALL && TagSet::DOUBLE.subset_of(ctags) && x.ty == Ty::F64 && !self.boxed_as.contains_key(&x.v) {
            (self.boxed_any_num(x), TagSet::DOUBLE)
        } else {
            (self.boxed(x), x.ty.tags())
        }
    }

    /// The tags that every class a store expects predicts for its field, if
    /// those are all the classes with such a field.
    fn mask_tags(&self) -> TagSet {
        match &self.store_mask {
            Some((classes, true)) => classes.iter().fold(TagSet::ALL, |a, &(_, t)| a.intersect(t)),
            _ => TagSet::ALL,
        }
    }

    /// `x` converted to type `to`, which it fits.
    fn convert(&mut self, x: Slot, to: Ty) -> mir::Value {
        match (x.ty, to) {
            (a, b) if a == b => x.v,
            (Ty::I32, Ty::F64) => self.inst(Opcode::I32ToF64, vec![x.v], Some(MType::F64_TOP)),
            (Ty::Obj(..), Ty::Obj(..) | Ty::ObjHint(_))
            | (Ty::ObjHint(_), Ty::ObjHint(_))
            | (Ty::Ctor(..), Ty::Ctor(..)) => self.weaken(x.v, to.mir()),
            (_, Ty::Val(t)) => {
                let v = self.boxed(x);
                self.weaken(v, MType::val(t))
            }
            (a, b) => unreachable!("convert {a:?} to {b:?}"),
        }
    }

    /// The type `op`'s rule gives its result on operands `args`: ranges
    /// and all, where the builder would otherwise declare the top of the
    /// representation.
    fn sig_result(&self, op: &Opcode, args: &[mir::Value]) -> MType {
        let tys: Vec<MType> = args.iter().map(|&v| self.f.ty(v)).collect();
        let sig = mir::ops::signature(op, &tys, &self.mm).expect("well-typed operands");
        sig.results.into_iter().chain(sig.outputs).next().expect("a result")
    }

    /// Integer `x op y` (`%` too) on int32s, for an int32 result: unchecked
    /// where the operands' ranges prove the result an int32 other than -0
    /// (a nonzero divisor for `%`: MIR.md §10.6), else checked, exiting on
    /// failure. Either way the result carries its range.
    fn int_arith(&mut self, op: ArithOp, x: mir::Value, y: mir::Value) -> mir::Value {
        let range = |v: mir::Value| match self.f.ty(v) {
            MType::I32(r) => r,
            _ => IRange::new(I32_MIN, I32_MAX),
        };
        if let Some(r) = mir::ops::i32_exact(op, range(x), range(y)) {
            return self.inst(Opcode::I32Wrap(op), vec![x, y], Some(MType::I32(r)));
        }
        let out = self.sig_result(&Opcode::I32Ovf(op), &[x, y]);
        self.guard(Opcode::I32Ovf(op), vec![x, y], out)
    }

    /// The exact value of the arithmetic at `p`, computed in doubles, if it was
    /// built without a check.
    fn exact(&mut self, p: Option<Pc>) -> Option<Slot> {
        let p = p?;
        let &(arith, operands) = self.wrapped.get(&p)?;
        let below = self.s.wrap_operands[&p];
        let [x, y] = [0, 1].map(|i| match self.exact(below[i]) {
            Some(x) => x.v,
            None => self.inst(Opcode::I32ToF64, vec![operands[i]], Some(MType::F64_TOP)),
        });
        let op = match arith {
            ArithOp::Add => F64Op::Add,
            ArithOp::Sub => F64Op::Sub,
            ArithOp::Mul => F64Op::Mul,
            ArithOp::Rem => unreachable!("`%` is never built without a check here"),
        };
        let v = self.inst(Opcode::F64Arith(op), vec![x, y], Some(MType::F64_TOP));
        Some(Slot { v, ty: Ty::F64 })
    }

    /// Whether `x` is a constant so large that a product with almost any
    /// integer leaves int32 (`h * 1103515245`).
    fn large_factor(&self, x: Slot) -> bool {
        matches!(self.f.ty(x.v), MType::I32(r) if r.lo == r.hi && r.lo.unsigned_abs() >= 1 << 22)
    }

    fn as_i32(&mut self, x: Slot) -> mir::Value {
        match x.ty {
            Ty::I32 => x.v,
            Ty::Val(_) => self.inst(
                Opcode::Unbox(UnboxKind::I32),
                vec![x.v],
                Some(MType::I32_TOP),
            ),
            t => unreachable!("as_i32 {t:?}"),
        }
    }

    fn as_f64(&mut self, x: Slot) -> mir::Value {
        match x.ty {
            Ty::F64 => x.v,
            Ty::I32 => self.inst(Opcode::I32ToF64, vec![x.v], Some(MType::F64_TOP)),
            Ty::Val(_) => self.inst(
                Opcode::Unbox(UnboxKind::F64Num),
                vec![x.v],
                Some(MType::F64_TOP),
            ),
            t => unreachable!("as_f64 {t:?}"),
        }
    }

    /// A number as an int32, by ToInt32.
    fn to_int32(&mut self, x: Slot) -> mir::Value {
        match x.ty {
            _ if x.ty.num() == Some(Num::I32) => self.as_i32(x),
            Ty::Val(_) => self.inst(Opcode::Unbox(UnboxKind::ToInt32), vec![x.v], Some(MType::I32_TOP)),
            _ => {
                let f = self.as_f64(x);
                self.inst(Opcode::ToInt32, vec![f], Some(MType::I32_TOP))
            }
        }
    }

    // --- exits ---------------------------------------------------------------

    /// The frame `st` as exit operands at `pc`, all `Val(⊤)`, recording the
    /// stack depth there.
    fn exit_operands(&mut self, pc: Pc, st: &[Slot]) -> Vec<mir::Value> {
        // Baseline has no elided arguments object: an exit whose state
        // holds the placeholder makes the real one first (into the frame
        // slots that hold it, and in the operands), at the exit's own cost.
        let mut st = st.to_vec();
        let ph = self.args_placeholder;
        let holds = |i: usize, x: &Slot| Some(x.v) == ph || self.args_locals.contains(&i) || self.args_copies.contains(&x.v);
        if ph.is_some() && st.iter().enumerate().any(|(i, x)| holds(i, x)) {
            let ok = self.new_block();
            let obj = self.f.add_param(ok, MType::val(TagSet::OBJECT));
            let err = self.new_block();
            // Retained as the exit has them (a dirty exit's are weakened).
            let live = std::mem::replace(&mut self.st, st.clone());
            self.retain_locals(&Opcode::ArgsObject);
            self.st = live;
            let (t, _) = self.f.add_inst(
                self.cur,
                self.s.elided_rest.map_or(Opcode::ArgsObject, Opcode::RestArray),
                vec![],
                &[],
                vec![
                    Edge {
                        block: ok,
                        args: vec![EdgeArg::Out(0)],
                    },
                    Self::goto(err),
                ],
            );
            self.f.witnesses[t] = Some(mir::func::Witness {
                may_kill: mir::types::KillPattern::ALL,
            });
            // Out of memory making it: throw with the state as it is.
            self.at(err);
            let saved = self.args_placeholder.take();
            let ops = self.exit_operands(pc, &st);
            let eop = self.exit_op(pc, true);
            self.term(eop, ops, vec![]);
            self.args_placeholder = saved;
            self.at(ok);
            for (i, x) in st.iter_mut().enumerate() {
                if Some(x.v) == ph || self.args_locals.contains(&i) || self.args_copies.contains(&x.v) {
                    if self.write_through(i) {
                        self.inst(Opcode::FrameStore(u32::try_from(i).unwrap()), vec![obj], None);
                    }
                    *x = Slot {
                        v: obj,
                        ty: Ty::Val(TagSet::OBJECT),
                    };
                }
            }
        }
        let st = &st[..];
        let depth = st.len() - self.frame_len();
        self.f
            .frame
            .depths
            .insert(pc, u32::try_from(depth).unwrap());
        // A slot dead at the exit's pc goes as `const.val dead`: baseline
        // never reads it before writing it, so the frame keeps whatever
        // (valid) value it has. A local that a generator clears when it leaves
        // the scope is cleared here too, so that the frame that it saves when it
        // yields doesn't keep an object alive.
        let live = self.s.live.get(&pc).cloned();
        let clear: BTreeSet<usize> = self.s.cleared_locals.iter().map(|&n| self.local_ix(n)).collect();
        let (mut dead, mut cleared) = (None, None);
        let mut ops = vec![];
        for (i, &x) in st.iter().enumerate() {
            // A written-through slot is already in the frame.
            let in_frame = self.write_through(i);
            let is_dead = in_frame
                || x.ty == Ty::Dead
                || live.as_ref().is_some_and(|l| i < l.len() && !l[i]);
            if is_dead && !in_frame && clear.contains(&i) {
                ops.push(*cleared.get_or_insert_with(|| self.const_val(ConstVal::Undefined)));
            } else if is_dead {
                let d = *dead.get_or_insert_with(|| self.const_val(ConstVal::Dead));
                ops.push(d);
            } else {
                // As it is: the lowering boxes it at the exit hub.
                ops.push(x.v);
            }
        }
        ops
    }

    fn exit_op(&self, pc: Pc, throw: bool) -> Opcode {
        let (nargs, nlocals) = (self.s.nargs, self.s.nlocals);
        if throw {
            Opcode::ExitThrow { pc, nargs, nlocals }
        } else {
            Opcode::Exit { pc, nargs, nlocals }
        }
    }

    /// The op's shared exit (or throw) block: the state before the op.
    fn exit_block(&mut self, throw: bool) -> mir::Block {
        let slot = if throw { self.throw_blk } else { self.exit_blk };
        if let Some(b) = slot {
            return b;
        }
        let saved = (self.cur, self.live);
        let b = self.new_block();
        self.at(b);
        let pre = self.pre.clone();
        let ops = if throw && crate::wasm::baseline::layout::throw_returns(self.s.script, self.pc) {
            // The throw exit only returns the error: no state.
            self.f
                .frame
                .depths
                .insert(self.pc, u32::try_from(pre.len() - self.frame_len()).unwrap());
            let d = self.const_val(ConstVal::Dead);
            vec![d; pre.len()]
        } else {
            self.exit_operands(self.pc, &pre)
        };
        let op = self.exit_op(self.pc, throw);
        self.term(op, ops, vec![]);
        (self.cur, self.live) = saved;
        if throw {
            self.throw_blk = Some(b);
        } else {
            self.exit_blk = Some(b);
        }
        b
    }

    /// Guard-at-defs (§8) for the result of the op just built, on top of
    /// the stack: guard it to the analysis's prediction `claim`. The op has
    /// happened, so a failure exits at `next`, the successor pc, with the
    /// result unguarded on the stack (§5.1's resume rule).
    fn guard_result(&mut self, claim: crate::facts::Claim, next: Pc, int_first: bool) {
        let prims = claim.prims();
        if claim.is_none() || claim.is_object() || prims.is_empty() {
            return;
        }
        let (op, ty) = match num_claim_ty(claim, int_first) {
            Some(Ty::I32) => (Opcode::GuardUnbox(UnboxKind::I32), Ty::I32),
            Some(Ty::F64) => (Opcode::GuardUnbox(UnboxKind::F64Num), Ty::F64),
            _ => return,
        };
        let x = self.top();
        let Ty::Val(tags) = x.ty else {
            return;
        };
        // A value already proven to have the tags the guard would test (a
        // typed field read under TYPES): the unbox alone, which cannot fail.
        let Opcode::GuardUnbox(kind) = op else { unreachable!() };
        if tags.is_nonempty_subset_of(kind.tags()) {
            let p = self.inst(Opcode::Unbox(kind), vec![x.v], Some(ty.mir()));
            self.st.pop();
            self.push(p, ty);
            return;
        }
        self.guard_top(op, ty, next);
    }

    /// `guard_result` for an element that the program tests: `undefined` passes
    /// too.
    fn guard_tested(&mut self, claim: crate::facts::Claim, next: Pc) {
        if claim.is_none() || claim.is_object() || claim.prims().is_empty() {
            return;
        }
        let tags = match num_claim_ty(claim, true) {
            Some(Ty::I32) => TagSet::INT32,
            Some(Ty::F64) => TagSet::NUMBER,
            _ => return,
        };
        let tags = tags.union(TagSet::prims(PRIM_UNDEFINED));
        if matches!(self.top().ty, Ty::Val(t) if !t.is_nonempty_subset_of(tags)) {
            self.guard_top(Opcode::GuardTags(tags), Ty::Val(tags), next);
        }
    }

    /// Replace the boxed top of the stack by the output of guard `op`. On failure,
    /// exit to `next`, before which the value was pushed.
    fn guard_top(&mut self, op: Opcode, ty: Ty, next: Pc) {
        let x = self.top();
        let depth = self.st.len() - self.frame_len();
        if self.s.depths.at(next) != Some(u32::try_from(depth).unwrap()) {
            return;
        }
        let st = self.st.clone();
        let saved = (self.cur, self.live);
        let fail = self.new_block();
        self.at(fail);
        let ops = self.exit_operands(next, &st);
        let eop = self.exit_op(next, false);
        self.term(eop, ops, vec![]);
        (self.cur, self.live) = saved;
        let ok = self.new_block();
        let p = self.f.add_param(ok, ty.mir());
        self.term(
            op,
            vec![x.v],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(ok);
        self.st.pop();
        self.push(p, ty);
    }

    fn site(&self, pc: Pc) -> crate::ids::Site {
        crate::ids::Site::new(self.s.sid, pc)
    }

    /// A fallible check: continue on success with its output (of type
    /// `out`), exit at the op's pc on failure.
    /// Layout `key`'s fields in slot order, each with its claim (MIR.md
    /// §2.3: the row a constructor builds, `stamp_ctors_in`), registered
    /// in the module's layout table for `init_field` and `publish_layout`.
    /// `None` if no constructor builds it, or the table already describes
    /// one of its slots otherwise.
    fn ctor_layout(&mut self, key: u32) -> Option<std::rc::Rc<Vec<(mir::entity::AtomId, MType)>>> {
        if let Some(l) = self.ctor_layouts.get(&key) {
            return l.clone();
        }
        let l = self.make_ctor_layout(key).map(std::rc::Rc::new);
        self.ctor_layouts.insert(key, l.clone());
        l
    }

    fn make_ctor_layout(&mut self, key: u32) -> Option<Vec<(mir::entity::AtomId, MType)>> {
        let ctx = self.s.ctx;
        // A constructor's row, or, for a construct through a shared
        // wrapper (`Class.create`'s), the site's or its init delegate's.
        let si = ctx
            .stamp_ctors_in
            .values()
            .chain(ctx.construct_sites_in.values())
            .chain(ctx.deleg_restamps_in.values())
            .find(|si| si.layout_id == key)?;
        let names = self.s.names?;
        let claims = ctx.layout_field_types_in.get(&crate::ids::LayoutKey::new(key).stamp());
        let out: Vec<(mir::entity::AtomId, MType)> = si
            .fields
            .iter()
            .map(|&n| {
                let a = self.mm.intern_atom(names.get(n).chars());
                let claim = match claims.and_then(|m| m.get(&n)).filter(|c| !c.is_none()) {
                    Some(&c) => MType::val(claim_tags(c)),
                    None => MType::VAL_TOP,
                };
                (a, claim)
            })
            .collect();
        let closed = self.s.ctx.closed_layouts_in.contains(&key);
        let l = self.mm.layouts.entry(crate::ids::LayoutKey::new(key)).or_default();
        l.closed |= closed;
        if l.fields.len() > out.len() {
            return None;
        }
        l.fields.resize(out.len(), None);
        for (i, &(a, claim)) in out.iter().enumerate() {
            match &l.fields[i] {
                None => l.fields[i] = Some(mir::module::FieldDef { name: a, claim }),
                Some(f) if f.name == a && f.claim == claim => {}
                Some(_) => return None,
            }
        }
        Some(out)
    }

    /// The layout a constructor `k`'s `this` is under construction for,
    /// and its TYPES, when a construct allocates it with `word`: the
    /// sentinel with `k`'s own early key (`CTOR_TYPES`).
    fn ctor_of_word(&mut self, k: ScriptId, word: u32) -> Option<(u32, bool)> {
        if !CTOR_TYPES || word & crate::wasm::mir::abi::CLASS_WORD_SENTINEL == 0 {
            return None;
        }
        let early = (word >> crate::wasm::mir::abi::EARLY_KEY_SHIFT) & 0xFFF;
        // A shared wrapper constructor has no row of its own: the site's
        // (`construct_sites_in`) put its key in the word.
        let key = match self.s.ctx.stamp_ctors_in.get(&k) {
            Some(si) => si.layout_id,
            None => early.checked_sub(1)?,
        };
        if early != key + 1 {
            return None;
        }
        self.ctor_layout(key)?;
        Some((key, word & crate::wasm::mir::abi::CLASS_WORD_SHALLOW != 0))
    }

    /// `recv.f` for an object under construction (§2.3) whose field `f`
    /// is already added: the field, typed by its claim where TYPES holds.
    /// `false` (nothing built) for any other access.
    fn ctor_get(&mut self, next: Pc, a: mir::entity::AtomId, recv: Slot) -> bool {
        let Ty::Ctor(key, n, t) = recv.ty else { return false };
        let Some(fields) = self.ctor_layout(key) else { return false };
        let Some(i) = fields.iter().position(|&(f, _)| f == a) else {
            return false;
        };
        if !n.contains(u32::try_from(i).unwrap()) {
            return false;
        }
        let claim = if t { fields[i].1 } else { MType::VAL_TOP };
        let r = self
            .js_dirty_exits(Opcode::LoadField(a), vec![recv.v], Some(claim), next, None)
            .unwrap();
        let tags = match claim {
            MType::Val(s) => s.tags,
            _ => TagSet::ALL,
        };
        let r = self.weaken(r, MType::val(tags));
        self.push(r, Ty::Val(tags));
        true
    }

    /// `recv.f = v` for an object under construction (§2.3): the add of
    /// the next field its layout predicts is an `init_field` (its value
    /// guarded to the field's claim, exiting here on a miss), advancing
    /// `recv` and every copy of it, and publishing the layout
    /// (`publish_layout`) once every field is there; a store to a field
    /// already added is a typed `store_field`. A boxed object a fence
    /// demoted from under construction (`ctor_hint`) is guarded back to
    /// the state the add expects (`guard.ctor`) first. `false` (nothing
    /// built) for any other store.
    fn ctor_set(&mut self, next: Pc, a: mir::entity::AtomId, recv: Slot, v: Slot) -> bool {
        let (key, t, hint) = match recv.ty {
            Ty::Ctor(key, _, t) => (key, t, None),
            Ty::Val(_) => match self.ctor_hint.get(&recv.v) {
                Some(&(key, n, t)) => (key, t, Some(n)),
                None => return false,
            },
            _ => return false,
        };
        let Some(fields) = self.ctor_layout(key) else { return false };
        let Some(i) = fields.iter().position(|&(f, _)| f == a) else {
            return false;
        };
        let iu = u32::try_from(i).unwrap();
        let n = match recv.ty {
            Ty::Ctor(_, n, _) => n,
            _ => hint.unwrap(),
        };
        if !n.contains(iu) && !n.may_add(iu) {
            return false;
        }
        let recv = if let Some(n) = hint {
            // The state the object was left in.
            let o = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![recv.v], MType::OBJ_TOP);
            let g = Opcode::GuardCtor {
                key: crate::ids::LayoutKey::new(key),
                n,
                types: t,
            };
            let ty = Ty::Ctor(key, n, t);
            let c = self.guard(g, vec![o], ty.mir());
            let s = Slot { v: c, ty };
            self.replace_slot(recv.v, s);
            s
        } else {
            recv
        };
        let all = FieldSet::prefix(u32::try_from(fields.len()).unwrap());
        // A leading store `new_this.init` already made (the value is the
        // formal's, which nothing before it can have changed).
        let pre = self.s.prefill_pcs.len();
        if self.s.prefill_pcs.get(i) == Some(&self.pc) && n == FieldSet::prefix(u32::try_from(pre).unwrap()) {
            if i + 1 == pre && n == all {
                self.publish_ctor(key, t, recv.v);
            }
            return true;
        }
        // The value, of the field's claim: statically, or guarded here.
        let claim = fields[i].1;
        let ctags = match claim {
            MType::Val(s) => s.tags,
            _ => TagSet::ALL,
        };
        let (x, xtags) = self.boxed_for_field(v, ctags);
        let x = if xtags.is_nonempty_subset_of(ctags) {
            self.weaken(x, claim)
        } else {
            self.guard(Opcode::GuardTags(ctags), vec![x], claim)
        };
        if n.contains(iu) {
            let x = if t { x } else { self.weaken(x, MType::VAL_TOP) };
            self.store_mask = Some((vec![(key + 1, ctags)], false));
            self.js_dirty_exits(Opcode::StoreField(a), vec![recv.v, x], None, next, Some(v));
            return true;
        }
        let ty = Ty::Ctor(key, n.with(iu), t);
        let o = self.guard(Opcode::InitField(a), vec![recv.v, x], ty.mir());
        let s = Slot { v: o, ty };
        self.replace_slot(recv.v, s);
        if n.with(iu) == all {
            self.publish_ctor(key, t, o);
        }
        true
    }

    /// The definition of property `a` of `recv` as `v` (`InitProp`): `ctor_set`
    /// if that adds a field. `false` for a field that `recv` already has.
    fn ctor_add(&mut self, next: Pc, a: mir::entity::AtomId, recv: Slot, v: Slot) -> bool {
        let (key, n) = match recv.ty {
            Ty::Ctor(key, n, _) => (key, n),
            Ty::Val(_) => match self.ctor_hint.get(&recv.v) {
                Some(&(key, n, _)) => (key, n),
                None => return false,
            },
            _ => return false,
        };
        let has = |i: usize| n.contains(u32::try_from(i).unwrap());
        self.ctor_layout(key)
            .and_then(|fields| fields.iter().position(|&(f, _)| f == a))
            .is_some_and(|i| !has(i))
            && self.ctor_set(next, a, recv, v)
    }

    /// Every field of layout `key` is on object `o`: the stamp. It ends
    /// construction, so it kills the claims on the object under
    /// construction, as its prediction witness says (§4.5); every copy of
    /// it is replaced by the published one.
    fn publish_ctor(&mut self, key: u32, t: bool, o: mir::Value) {
        let pty = Ty::Obj(KeyRange::one(crate::ids::LayoutKey::new(key)), t, true);
        let (inst, rs) = self.f.add_inst(self.cur, Opcode::PublishLayout, vec![o], &[pty.mir()], vec![]);
        self.f.witnesses[inst] = Some(mir::func::Witness {
            may_kill: mir::types::KillPattern::of(mir::types::KillSet::CONSTRUCTING),
        });
        self.replace_slot(o, Slot { v: rs[0], ty: pty });
        // A builder run's only constructing object is its own `this`, so
        // the frame's `this` is now this published object (a standalone
        // constructor's raw `this` slot never saw the guard that refined
        // its boxed copy): `ctor_stamp` then has nothing left to do.
        if !self.s.derived && self.s.ctx.stamp_ctors_in.get(&self.s.sid).is_some_and(|si| si.layout_id == key) {
            self.st[0] = Slot { v: rs[0], ty: pty };
        }
    }

    /// An object under construction `x` passed as a callee's `this`
    /// (`inline_call_this`): the callee, built for it, gets `x` itself;
    /// this frame continues with `boxed` (its boxed copy), hinted
    /// (`ctor_hint`), since the callee may add fields or publish it.
    fn ctor_pass(&mut self, x: Slot, boxed: mir::Value) -> mir::Value {
        let Ty::Ctor(k, n, t) = x.ty else { unreachable!("ctor_pass of {:?}", x.ty) };
        self.ctor_hint.insert(boxed, (k, n, t));
        let y = Slot {
            v: boxed,
            ty: Ty::Val(TagSet::OBJECT),
        };
        for s in self.st.iter_mut().chain(self.pre.iter_mut()).filter(|s| s.v == x.v) {
            *s = y;
        }
        self.renames.push((x.v, y));
        x.v
    }

    /// The construction state that the object in `x` is in, or that it was left in
    /// (`ctor_hint`).
    fn ctor_state(&self, x: Slot) -> Option<(u32, FieldSet, bool)> {
        match x.ty {
            Ty::Ctor(k, n, t) => Some((k, n, t)),
            Ty::Val(_) => self.ctor_hint.get(&x.v).copied(),
            // Published: every field.
            Ty::Obj(keys, t, _) if keys.lo == keys.hi => {
                let n = self.ctor_layouts.get(&keys.lo.get())?.as_ref()?.len();
                Some((keys.lo.get(), FieldSet::prefix(u32::try_from(n).ok()?), t))
            }
            _ => None,
        }
    }

    /// At a return, the construction state `this` is left in
    /// (`this_out`), or was in before an op that can add properties to it.
    fn note_this_out(&mut self, result: Slot) {
        // A derived constructor returns its object.
        let this = if self.s.derived { Some(&result) } else { self.st.first() };
        let now = this.and_then(|&x| self.ctor_state(x));
        self.this_out = Some(match self.this_out {
            None => now,
            Some(prev) if prev == now => now,
            Some(_) => None,
        });
    }

    /// The state of an object under construction `boxed`, passed to
    /// inlined `targets` as `this`, after them: every callee's `this_out`,
    /// where they agree, is its next use's guard (`ctor_hint`), or its class if
    /// they published it.
    fn ctor_after(&mut self, targets: &[(ScriptId, std::rc::Rc<super::inline::Callee>)], boxed: mir::Value) {
        let outs: Vec<Option<(u32, FieldSet, bool)>> = targets.iter().map(|(_, c)| c.this_out).collect();
        match outs.first() {
            Some(&Some(o)) if outs.iter().all(|&x| x == Some(o)) => {
                let fields = self.ctor_layout(o.0).map_or(0, |fields| fields.len());
                if o.1 == FieldSet::prefix(u32::try_from(fields).unwrap()) {
                    self.ctor_hint.remove(&boxed);
                    self.val_cls.insert(boxed, o.0);
                } else {
                    self.ctor_hint.insert(boxed, o);
                }
            }
            _ => {
                self.ctor_hint.remove(&boxed);
            }
        }
    }

    /// The index in layout `key` of the field that the field initializer called
    /// at `self.pc` defines.
    fn initializer_field(&mut self, key: u32) -> Option<u32> {
        use crate::likelier::initializers::FieldName;
        use crate::source::{SourceObject, SourceObjectId};
        let ctx = self.s.ctx;
        let k = ctx.facts.init_calls.get(&self.site(self.pc))?;
        let SourceObject::Script(script) = ctx.source.object(SourceObjectId::new(k.get())) else {
            return None;
        };
        let a = match crate::likelier::initializers::field_name(ctx.source, &ctx.facts.private_names, script)? {
            FieldName::Atom(name) => match ctx.source.object(name) {
                SourceObject::String(name) => self.mm.intern_atom(name.chars()),
                _ => return None,
            },
            FieldName::Private(name) => self.private_atom(name)?,
        };
        let i = self.ctor_layout(key)?.iter().position(|&(f, _)| f == a)?;
        u32::try_from(i).ok()
    }

    /// A boxed receiver `x` a fence demoted from under construction
    /// (`ctor_hint`), guarded back to the state it was left in, for a call
    /// whose callees are built for it; exiting here on a miss.
    fn ctor_reguard(&mut self, x: Slot) -> Option<Slot> {
        let &(k, n, t) = self.ctor_hint.get(&x.v)?;
        if !matches!(x.ty, Ty::Val(_)) {
            return None;
        }
        let o = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![x.v], MType::OBJ_TOP);
        let g = Opcode::GuardCtor {
            key: crate::ids::LayoutKey::new(k),
            n,
            types: t,
        };
        let ty = Ty::Ctor(k, n, t);
        let c = self.guard(g, vec![o], ty.mir());
        let s = Slot { v: c, ty };
        self.replace_slot(x.v, s);
        Some(s)
    }

    /// Replace every copy of `old` in the state with `new` (the receiver
    /// of an `init_field`, advanced; published). For an object under
    /// construction, every slot of its layout's constructing type is it:
    /// a builder run's only such object is its own `this` (another's, an
    /// inlined `new`'s, lives in that callee's run, and leaves it boxed),
    /// though a join may have given it a second value (an operand copy
    /// made a block param), whose claim the add has made stale.
    fn replace_slot(&mut self, old: mir::Value, new: Slot) {
        let key = match new.ty {
            Ty::Ctor(k, ..) => Some(k),
            Ty::Obj(keys, ..) if keys.lo == keys.hi => Some(keys.lo.get()),
            _ => None,
        };
        let mut olds = vec![old];
        // A join gives each slot a separate param, so copies of an object under
        // construction can be other values. They change state together.
        for x in self.st.iter().filter(|x| x.v != old && matches!(x.ty, Ty::Val(_))) {
            if self.ctor_hint.get(&x.v).is_some_and(|h| Some(h.0) == key) {
                match new.ty {
                    Ty::Ctor(k, n, t) => self.ctor_hint.insert(x.v, (k, n, t)),
                    _ => self.ctor_hint.remove(&x.v),
                };
            }
        }
        for x in self.st.iter_mut() {
            let same = x.v == old || matches!(x.ty, Ty::Ctor(k, ..) if Some(k) == key);
            if same && x.v != new.v {
                if !olds.contains(&x.v) {
                    olds.push(x.v);
                }
                *x = new;
            }
        }
        for o in olds {
            self.renames.push((o, new));
        }
    }

    /// A guard whose failure cannot happen (it restates what the op before
    /// it made so): its fail edge is unreachable.
    fn assert_guard(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        let ok = self.new_block();
        let p = self.f.add_param(ok, out);
        let never = self.new_block();
        self.term(
            op,
            args,
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(never),
            ],
        );
        self.at(never);
        self.term(Opcode::Unreachable, vec![], vec![]);
        self.at(ok);
        p
    }

    fn guard(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        let ok = self.new_block();
        let p = self.f.add_param(ok, out);
        let fail = self.exit_block(false);
        self.term(
            op,
            args,
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(ok);
        p
    }

    /// A method's `this`, guarded once to the layouts the analysis
    /// predicts for it (`this_layouts`), exiting here (nothing has
    /// happened yet) on a miss. Its field accesses then fold their own
    /// guards into this one while no fence intervenes (§10.1), and their
    /// IC fallbacks go with them.
    fn guard_this_layout(&mut self) {
        if !THIS_ENTRY_GUARD {
            return;
        }
        let ctx = self.s.ctx;
        let sid = self.s.sid;
        // A constructor compiled standalone (§2.3; not inlined at a `new`):
        // its `this` is hinted as `create_this` makes it, under
        // construction for the constructor's own layout with no field yet,
        // so its first add guards that state (`guard.ctor K, 0`, exiting on
        // a miss: a call without `new`, an object made elsewhere) and its
        // adds are `init_field`s, as in an inlined construct.
        // A derived constructor has no object until its `super` call.
        if CTOR_TYPES && !self.s.derived && matches!(self.top().ty, Ty::Val(_)) {
            if let Some(si) = ctx.stamp_ctors_in.get(&sid) {
                let key = si.layout_id;
                if self.ctor_layout(key).is_some() {
                    let t = self.s.types_bit(key) != 0;
                    let v = self.top().v;
                    self.ctor_hint.insert(v, (key, FieldSet::EMPTY, t));
                }
            }
        }
        let Some(&(lo, hi)) = ctx.facts.this_layouts.get(&sid) else {
            return;
        };
        // A constructor's `this` is still being built: known so where the
        // inlining `new` passed it (`Ctor`), else left unguarded; so is a
        // method a constructor calls on it (`ctor_publish`: early
        // publication stamps it only once every field is there), whose
        // accesses guard it each, reading through the IC on a miss.
        if matches!(self.top().ty, Ty::Ctor(..))
            || ctx.stamp_ctors_in.contains_key(&sid)
            || ctx.deleg_restamps_in.contains_key(&sid)
            || ctx.facts.ctor_publish.contains_key(&sid)
            || ctx.this_layouts_in.get(&sid).is_some_and(|l| l.init_home)
        {
            return;
        }
        let x = self.top();
        let keys = KeyRange { lo, hi };
        // Identity and TYPES are what MIR code relies on (MIR.md §4.3): where the layouts
        // type their fields, the guard proves TYPES too, and `this`'s
        // field reads are of their predicted types unchecked.
        let types = (lo.get()..=hi.get()).all(|k| self.s.types_bit(k) != 0);
        // A `this` the inlining call passes proven so already.
        if let Ty::Obj(k2, t2, true) = x.ty {
            if keys.contains(&k2) && (t2 || !types) {
                return;
            }
        }
        let v = self.boxed(x);
        let o = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![v], MType::OBJ_TOP);
        // SLOTS too: `this`'s accesses have slot predictions.
        let ty = Ty::Obj(keys, types, true);
        let g = self.guard(Opcode::GuardLayout { keys, types, slots: true, closed: false }, vec![o], ty.mir());
        self.st.pop();
        self.push(g, ty);
    }

    /// Boxed `v` as narrow object type `t` (`Native`, `Ta`): unboxed, then
    /// its kind guarded, branching to `fail` on a miss.
    fn guard_narrow(&mut self, v: mir::Value, t: Ty, fail: mir::Block) -> mir::Value {
        let kind = match t {
            Ty::Native => ObjKind::Native,
            Ty::Ta(k) => ObjKind::TypedArray(k),
            t => unreachable!("guard_narrow to {t:?}"),
        };
        let ok = self.new_block();
        let u = self.f.add_param(ok, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![v],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(ok);
        let ok = self.new_block();
        let o = self.f.add_param(ok, t.mir());
        self.term(
            Opcode::GuardKind(kind),
            vec![u],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(ok);
        o
    }

    /// An element access at `pc` the analysis predicts on a typed array of
    /// kind k (`ta_elem_sites`), with an int32 key: the receiver as that
    /// typed array (proven by its slot, or guarded here, exiting on a
    /// miss, every slot holding it refined), the raw index and the kind.
    fn ta_elem(&mut self, pc: Pc, recv: Slot, key: Slot) -> Option<(mir::Value, mir::Value, crate::opsem::TaKind)> {
        let k = match recv.ty {
            Ty::Ta(k) => k,
            _ => *self.s.ctx.facts.ta_elem_sites.get(&self.site(pc))?,
        };
        if !TA_ELEMS || key.ty.num() != Some(Num::I32) {
            return None;
        }
        let o = match recv.ty {
            Ty::Ta(_) => recv.v,
            Ty::Obj(..) | Ty::ObjHint(_) | Ty::Native => {
                self.guard(Opcode::GuardKind(ObjKind::TypedArray(k)), vec![recv.v], Ty::Ta(k).mir())
            }
            Ty::Val(t) if TagSet::OBJECT.subset_of(t) => {
                let u = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![recv.v], MType::OBJ_TOP);
                let o = self.guard(Opcode::GuardKind(ObjKind::TypedArray(k)), vec![u], Ty::Ta(k).mir());
                for x in self.st.iter_mut() {
                    if x.v == recv.v {
                        *x = Slot { v: o, ty: Ty::Ta(k) };
                    }
                }
                o
            }
            _ => return None,
        };
        let i = self.as_i32(key);
        Some((o, i, k))
    }

    /// Whether the read of a typed array at `pc` has a raw number as its result,
    /// where any other value exits to `next`.
    fn ta_read_is_number(&self, pc: Pc, next: Pc) -> bool {
        let claim = self.s.ctx.facts.elem_sites.get(&self.site(pc)).copied().unwrap_or_default();
        let depth = self.st.len() - self.frame_len() + 1;
        (claim.is_none() || claim.prims().subset_of(crate::opsem::NUM))
            && !self.entry_end.is_some_and(|end| pc <= end)
            && !self.s.tested_elems.contains(&pc)
            && ELEM_DATA
            && self.s.depths.at(next) == Some(u32::try_from(depth).unwrap())
    }

    /// Element `i` of typed array `o` of kind `k`, unboxed. Out of bounds, it is
    /// what the generic read of `recv[key]` gives, or an exit to `next` if that
    /// isn't a number.
    fn load_ta_number(
        &mut self,
        o: mir::Value,
        i: mir::Value,
        k: crate::opsem::TaKind,
        recv: Slot,
        key: Slot,
        next: Pc,
    ) -> Slot {
        let uint32 = k == crate::opsem::TaKind::Uint32;
        let (raw, ty) = match k {
            _ if uint32 => (MType::int_range(0, u32::MAX.into()), Ty::F64),
            _ if k.is_float() => (MType::F64_TOP, Ty::F64),
            _ => (MType::I32_TOP, Ty::I32),
        };
        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
        let p = self.f.add_param(ok, raw);
        let r = self.f.add_param(join, ty.mir());
        let to = |block, v| Edge { block, args: vec![v] };
        self.term(Opcode::LoadTa, vec![o, i], vec![to(ok, EdgeArg::Out(0)), Self::goto(generic)]);
        self.at(ok);
        let p = if uint32 { self.inst(Opcode::IntToF64, vec![p], Some(MType::F64_TOP)) } else { p };
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(p))]);
        self.at(generic);
        let (x, kb) = (self.boxed(recv), self.boxed(key));
        let v = self.get_elem(x, kb);
        self.push(v, Ty::Val(TagSet::ALL));
        self.guard_result(k.elem_claim(), next, true);
        let x = self.pop();
        assert_eq!(x.ty, ty, "the guard unboxes the element");
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(x.v))]);
        self.at(join);
        Slot { v: r, ty }
    }

    /// An element access at `pc` the analysis predicts on an array with an
    /// int32 key: the receiver as a native object (proven by its slot, or
    /// guarded here, exiting on a miss, and every slot holding it then
    /// refined) and the raw index. `None` for anything else.
    fn native_elem(&mut self, pc: Pc, recv: Slot, key: Slot) -> Option<(mir::Value, mir::Value)> {
        // The analysis saw the site read numbers or objects (not a string's
        // characters), write, or only see arrays.
        let site = self.site(pc);
        let facts = &self.s.ctx.facts;
        let predicted = facts.array_recv_sites.contains(&site)
            || facts.elem_write_sites.contains_key(&site)
            || facts.elem_sites.get(&site).is_some_and(|c| {
                c.is_object() || (!c.prims().is_empty() && c.prims().subset_of(crate::opsem::NUM))
            });
        if !NATIVE_ELEMS
            || (recv.ty != Ty::Native && !predicted)
            || key.ty.num() != Some(Num::I32)
            || !TagSet::OBJECT.subset_of(recv.ty.tags())
        {
            return None;
        }
        let i = self.as_i32(key);
        let o = match recv.ty {
            Ty::Native => recv.v,
            Ty::Obj(..) | Ty::ObjHint(_) => self.guard(
                Opcode::GuardKind(ObjKind::Native),
                vec![recv.v],
                Ty::Native.mir(),
            ),
            Ty::Val(_) => {
                let u = self.guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![recv.v], MType::OBJ_TOP);
                let o = self.guard(Opcode::GuardKind(ObjKind::Native), vec![u], Ty::Native.mir());
                for x in self.st.iter_mut() {
                    if x.v == recv.v {
                        *x = Slot { v: o, ty: Ty::Native };
                    }
                }
                o
            }
            _ => return None,
        };
        Some((o, i))
    }

    /// Receiver `recv` of a typed site, when its slot type proves the
    /// site's layouts: the object (for an `ObjHint`, guarded again,
    /// exiting here on a miss, and every slot holding it refined), and
    /// the site as it applies to it: with TYPES only if the slot has the
    /// bit proven (a site that would guard for the bit reads under
    /// identity alone, and its claim is guarded at the def).
    fn proven_recv(&mut self, recv: Slot, site: &TypedSite) -> Option<(mir::Value, TypedSite)> {
        let (keys, types, slots) = match recv.ty {
            Ty::Obj(keys, types, slots) => (keys, Some(types), slots),
            Ty::ObjHint(keys) => (keys, None, false),
            _ => return None,
        };
        let want = KeyRange {
            lo: crate::ids::LayoutKey::new(site.lo),
            hi: crate::ids::LayoutKey::new(site.hi),
        };
        if !want.contains(&keys) {
            return None;
        }
        let site = TypedSite {
            types: site.types && types == Some(true),
            ..*site
        };
        // A field with a slot prediction needs SLOTS proven: a receiver
        // proven without it (or only hinted) is guarded (again) with it.
        let o = match types {
            Some(_) if slots || !site.slotted => recv.v,
            _ => {
                let t = types.unwrap_or(false);
                let s = site.slotted;
                let ty = Ty::Obj(keys, t, s);
                let g = self.guard(Opcode::GuardLayout { keys, types: t, slots: s, closed: false }, vec![recv.v], ty.mir());
                for x in self.st.iter_mut() {
                    if x.v == recv.v {
                        *x = Slot { v: g, ty };
                    }
                }
                g
            }
        };
        Some((o, site))
    }

    /// A fused global's read (§3): while its fuse is armed the read is the
    /// literal, else exit here. False (nothing emitted) for a literal that
    /// is not a primitive constant.
    fn fused_gname(&mut self, name: mir::entity::AtomId, fg: crate::wasm::translate::FusedGname) -> bool {
        use crate::wasm::translate::{TAG_BOOLEAN, TAG_CLEAR, TAG_INT32, TAG_NULL, TAG_UNDEFINED};
        let (tag, payload) = (fg.boxed >> 32, fg.boxed as u32);
        if !(tag == TAG_INT32
            || tag < u64::from(TAG_CLEAR)
            || tag == TAG_BOOLEAN
            || tag == TAG_NULL
            || tag == TAG_UNDEFINED)
        {
            return false;
        }
        let found = self.mm.fuses.iter().find(|(_, d)| d.addr == fg.fuse_addr).map(|(f, _)| f);
        let fid = match found {
            Some(f) => f,
            None => self.mm.fuses.push(mir::module::FuseDef {
                name: self.mm.atoms[name].to_string(),
                addr: fg.fuse_addr,
            }),
        };
        self.guard(Opcode::CheckFuse(fid), vec![], MType::Fact(mir::types::FactKind::Fuse(fid)));
        let (v, ty) = if tag == TAG_INT32 {
            (self.const_i32(payload as i32), Ty::I32)
        } else if tag < u64::from(TAG_CLEAR) {
            (self.const_f64(f64::from_bits(fg.boxed)), Ty::F64)
        } else if tag == TAG_BOOLEAN {
            (self.inst(Opcode::ConstBool(payload != 0), vec![], Some(MType::Bool)), Ty::Bool)
        } else if tag == TAG_NULL {
            (self.const_val(ConstVal::Null), Ty::Val(TagSet::prims(PRIM_NULL)))
        } else {
            (self.const_val(ConstVal::Undefined), Ty::Val(TagSet::prims(PRIM_UNDEFINED)))
        };
        self.push(v, ty);
        true
    }

    /// The environment `hops` links up the chain from the activation's
    /// (which is fixed: see `build`).
    fn env_at(&mut self, hops: u16) -> mir::Value {
        let env = MType::Obj(ObjInfo::kind(ObjKind::Env));
        let mut e = self.inst(Opcode::EnvCurrent, vec![], Some(env.clone()));
        for _ in 0..hops {
            e = self.inst(Opcode::EnvParent, vec![e], Some(env.clone()));
        }
        e
    }

    /// The atom that stands for private name `name`, declared in the module.
    fn private_atom(&mut self, name: crate::ids::NameId) -> Option<mir::entity::AtomId> {
        let names = self.s.names?;
        let p = *self.s.ctx.facts.private_names.get(name)?;
        let a = self.mm.intern_atom(names.get(name).chars());
        let leader = self.mm.intern_atom(names.get(p.leader).chars());
        self.mm.privates.insert(a, mir::module::PrivateDef { leader, index: p.index, symbol: p.symbol });
        Some(a)
    }

    /// The symbol of private name `name`, the variable `hops` environments up,
    /// after a check that it is the one that the name stands for. Exits
    /// otherwise.
    fn private_key(&mut self, hops: u16, name: crate::ids::NameId) -> Option<Slot> {
        let leader = self.s.ctx.facts.private_names.get(name)?.leader;
        let slot = self.s.ctx.facts.private_names.get(leader)?.slot;
        let a = self.private_atom(name)?;
        let first = self.private_atom(leader)?;
        let e = self.env_at(hops);
        self.guard(
            Opcode::CheckPrivate(first, crate::ids::EnvSlot::new(slot)),
            vec![e],
            MType::Fact(mir::types::FactKind::Private(first)),
        );
        let ty = Ty::PrivateKey(a);
        let v = self.inst(Opcode::PrivateKey(a), vec![], Some(ty.mir()));
        Some(Slot { v, ty })
    }

    /// Returns whether `recv` has name `a`, for a `CheckPrivateField` whose
    /// result follows from the known layout of `recv` or from a guard of its
    /// predicted one. `None` if the check throws or has no prediction.
    fn private_check(&mut self, pc: Pc, recv: Slot, a: mir::entity::AtomId, cond: u32) -> Option<mir::Value> {
        const THROW_HAS: u32 = 0;
        const THROW_HAS_NOT: u32 = 1;
        let hint = self.ctor_hint.get(&recv.v).map(|&(key, ..)| key);
        let recv = match hint.and_then(|key| self.ctor_layout(key)) {
            Some(fields) if fields.iter().any(|&(f, _)| f == a) => self.ctor_reguard(recv).unwrap_or(recv),
            _ => recv,
        };
        // Both declare the fields of the layout in the module.
        if let Ty::Ctor(key, ..) = recv.ty {
            self.ctor_layout(key);
        }
        let site = self.typed_site(pc, a).or_else(|| self.hinted_site(recv.v, a));
        let held = match self.f.ty(recv.v) {
            MType::Obj(o) => o.layout.and_then(|c| mir::ops::private_held(&self.mm, &c, a)),
            _ => None,
        };
        if let Some(has) = held {
            let throws = if has { cond == THROW_HAS } else { cond == THROW_HAS_NOT };
            return (!throws).then(|| self.inst(Opcode::PrivateHas(a, has), vec![recv.v], Some(MType::Bool)));
        }
        if cond == THROW_HAS {
            return None;
        }
        let site = site.filter(|site| site.slotted)?;
        if let Some((o, _)) = self.proven_recv(recv, &site) {
            return Some(self.inst(Opcode::PrivateHas(a, true), vec![o], Some(MType::Bool)));
        }
        let kind = self.private_check_kind;
        let (x, k) = (self.boxed(recv), self.top().v);
        let (join, generic) = (self.new_block(), self.new_block());
        let r = self.f.add_param(join, MType::Bool);
        let o = self.guard_layout_or(x, &site, generic);
        let has = self.inst(Opcode::PrivateHas(a, true), vec![o], Some(MType::Bool));
        self.jump_with(join, has);
        self.at(generic);
        let has = self.js_static(Opcode::PrivateCheck(cond, kind), vec![x, k], MType::val(TagSet::BOOLEAN));
        let has = self.inst(Opcode::Unbox(UnboxKind::Bool), vec![has], Some(MType::Bool));
        self.jump_with(join, has);
        self.at(join);
        Some(r)
    }

    fn jump_with(&mut self, block: mir::Block, v: mir::Value) {
        let args = vec![EdgeArg::Value(v)];
        self.term(Opcode::Jump, vec![], vec![Edge { block, args }]);
    }

    /// The atom for gcthing `index` (a name), in the module's table.
    fn atom(&mut self, index: u32) -> R<mir::entity::AtomId> {
        let gc = *self
            .s
            .script
            .gcthings
            .get(usize::try_from(index).unwrap())
            .ok_or_else(|| format!("name index {index} out of range"))?;
        match self.s.ctx.source.object(gc) {
            crate::source::SourceObject::String(s) => Ok(self.mm.intern_atom(s.chars())),
            _ => Err(format!("name index {index} is not a string")),
        }
    }

    /// The analysis's layout prediction for the property access at `pc`
    /// (`prop_sites`), with its field recorded in the module's layouts;
    /// `None` without one, or when it disagrees with another site's
    /// description of the same slot.
    fn typed_site(&mut self, pc: Pc, name: mir::entity::AtomId) -> Option<TypedSite> {
        let ps = *self
            .s
            .ctx
            .prop_sites_in
            .get(&crate::ids::Site::new(self.s.sid, pc))?;
        self.site_for(ps.layout_id, ps.hi_layout_id, ps.slot, ps.claim, ps.shallow_possible, name)
    }

    /// The classes a store of field `name` at `pc` through `recv` checks
    /// its value against (`FIELD_MASKS`), each with its own predicted type
    /// for the field, as an IC validating the object's class before it
    /// stores: every class typing the field (complete) where they are few,
    /// else those the receiver is predicted of (the site row's, the hinted
    /// class, or, through `this`, the script's own row or the layout its
    /// constructor builds).
    fn field_claim(&mut self, pc: Pc, name: mir::entity::AtomId, recv: Slot) -> Option<(Vec<(u32, TagSet)>, bool)> {
        if !FIELD_MASKS {
            return None;
        }
        // A name the analysis never interned is a field no class types.
        // Spelled out rather than declined: whether a lookup succeeds must
        // not depend on what codegen interned before this build, which
        // reads the analysis-time names (and runs in parallel).
        let all = match self.s.names?.lookup(self.mm.atoms[name].chars()) {
            Some(n) => self.s.name_classes(n),
            None => std::rc::Rc::new(vec![]),
        };
        if all.len() <= MAX_STORE_CLASSES {
            return Some((all.to_vec(), true));
        }
        let site = crate::ids::Site::new(self.s.sid, pc);
        let (lo, hi) = if let Some(ps) = self.s.ctx.prop_sites_in.get(&site) {
            (ps.layout_id, ps.hi_layout_id)
        } else if let Some(&cls) = self.val_cls.get(&recv.v) {
            (cls, cls)
        } else if recv.v == self.st.first().map(|x| x.v)? || self.this_vals.contains(&recv.v) {
            let ctx = self.s.ctx;
            let sid = self.s.sid;
            if let Some(li) = ctx.this_layouts_in.get(&sid) {
                (li.layout_id, li.hi_layout_id)
            } else if let Some(si) = ctx.stamp_ctors_in.get(&sid).or_else(|| ctx.deleg_restamps_in.get(&sid)) {
                (si.layout_id, si.layout_id)
            } else if let Some(ctors) = ctx.facts.ctor_publish.get(&sid) {
                // A construction delegate (`ctor_publish`): the layouts
                // of the constructors whose objects it may be building.
                let keys: Vec<u32> = ctors
                    .iter()
                    .filter_map(|c| Some(ctx.stamp_ctors_in.get(c)?.layout_id + 1))
                    .collect();
                let some: Vec<(u32, TagSet)> = all.iter().copied().filter(|(k, _)| keys.contains(k)).collect();
                return Some((some, false));
            } else {
                return None;
            }
        } else {
            return None;
        };
        let some: Vec<(u32, TagSet)> = all.iter().copied().filter(|&(k, _)| k > lo && k <= hi + 1).collect();
        Some((some, false))
    }

    /// A property access with no site row, through a receiver the analysis
    /// hints one class for (`val_cls`: advisory, from
    /// `arg_cls` and `field_cls_sites`): that class's field, from its
    /// layout row (`this_layouts_in`). The hint is unchecked; the typed
    /// access guards it, reading through the IC on a miss.
    fn hinted_site(&mut self, recv: mir::Value, name: mir::entity::AtomId) -> Option<TypedSite> {
        if !CLS_HINTS {
            return None;
        }
        let cls = *self.val_cls.get(&recv)?;
        let n = self.s.names?.lookup(self.mm.atoms[name].chars())?;
        let (slot, claim) = self.s.layout_field(cls, n)?;
        self.site_for(cls, cls, slot, claim, true, name)
    }

    /// The accessor an accessor-site property access calls
    /// (`accessor_sites`, the modeled `Object.defineProperty` accessors):
    /// the site's resolved getter or setter, or, for a name registered as
    /// an accessor somewhere, `None` (probed without a static target).
    /// `None` outright where neither applies.
    fn accessor_site(&self, pc: Pc, a: mir::entity::AtomId, set: bool) -> Option<Option<ScriptId>> {
        let facts = &self.s.ctx.facts;
        match facts.accessor_sites.get(&self.site(pc)) {
            Some(&(k, kind)) if kind == u8::from(set) => return Some(Some(k)),
            _ => {}
        }
        let n = self.s.names?.lookup(self.mm.atoms[a].chars())?;
        facts.accessor_names.contains(&n).then_some(None)
    }

    /// `recv.a` at an accessor site: the receiver's shape probed in the
    /// runtime's accessor-call cache (`accessor.probe`), the getter it
    /// finds called with `recv` as `this` (directly, where the site
    /// resolves it); any other receiver reads through the IC.
    /// The name a property key slot is, where MIR knows it is one string
    /// constant that is not an array index. (An index string named so would
    /// be right too, the engine canonicalizing its key; it is left to the
    /// element paths, which are faster for it.)
    fn const_key_atom(&self, key: Slot) -> Option<mir::entity::AtomId> {
        if let Ty::PrivateKey(a) = key.ty {
            return Some(a);
        }
        // Through the boxing a local's store adds.
        let mut v = key.v;
        let a = loop {
            if let MType::Str(info) = self.f.ty(v) {
                if let Some(a) = info.atom {
                    break a;
                }
            }
            match self.f.values[v].def {
                mir::func::ValueDef::Result(i, 0) => match self.f.insts[i].op {
                    Opcode::Box | Opcode::Weaken => v = self.f.insts[i].args[0],
                    Opcode::ConstStr(a) => break a,
                    _ => return None,
                },
                _ => return None,
            }
        };
        (!crate::likelier::types::is_index_name(self.mm.atoms[a].chars())).then_some(a)
    }

    /// The length of the elided arguments object or rest array.
    fn elided_length(&mut self) -> mir::Value {
        let first = self.s.elided_rest.unwrap_or(0);
        let ty = MType::i32_range(0, i64::from(i32::MAX));
        if let Some(n) = self.s.ictx.argc {
            return self.const_i32(i32::try_from(n.saturating_sub(first)).unwrap());
        }
        let n = self.inst(Opcode::ArgsLength, vec![], Some(ty));
        if first == 0 {
            return n;
        }
        // Fewer arguments than formals leave the array empty.
        let first = self.const_i32(i32::try_from(first).unwrap());
        let some = self.inst(Opcode::Cmp(NumRepr::I32, Cc::Gt), vec![n, first], Some(MType::Bool));
        let (more, join) = (self.new_block(), self.new_block());
        let r = self.f.add_param(join, ty);
        let zero = self.const_i32(0);
        let to_join = |v| Edge {
            block: join,
            args: vec![EdgeArg::Value(v)],
        };
        self.term(Opcode::Br, vec![some], vec![Self::goto(more), to_join(zero)]);
        self.at(more);
        let len = self.inst(Opcode::I32Wrap(ArithOp::Sub), vec![n, first], Some(MType::I32_TOP));
        let len = self.assert_guard(Opcode::GuardRange(mir::types::IRange::new(0, i64::from(i32::MAX))), vec![len], ty);
        self.term(Opcode::Jump, vec![], vec![to_join(len)]);
        self.at(join);
        r
    }

    /// `GetProp` of name `a` off `recv` at `pc` (`next` its successor): an
    /// element read whose key is a string constant builds this too.
    fn get_prop_op(&mut self, pc: Pc, next: Pc, a: mir::entity::AtomId, recv: Slot) -> R<()> {
        // The elided arguments object's length: the actual count.
        if self.s.args_reads.as_ref().is_some_and(|r| r.contains(&pc)) {
            let n = self.elided_length();
            self.push(n, Ty::I32);
            return Ok(());
        }
        // A typed array's `length` isn't read from its length slot: the kind
        // guard proves the class, but an own `length` property or a replaced
        // getter on the prototype may shadow the builtin one.
        if self.mm.atoms[a].chars() == "length".encode_utf16().collect::<Vec<u16>>().as_slice()
            && self.length_op(pc, recv)
        {
            return Ok(());
        }
        if self.ctor_get(next, a, recv) {
            return Ok(());
        }
        if self.accessor_get(pc, next, a, recv) {
            return Ok(());
        }
        if self.method_get(next, a, recv) {
            return Ok(());
        }
        let site = self
            .typed_site(pc, a)
            .or_else(|| self.hinted_site(recv.v, a))
            .or_else(|| self.named_site(recv, a));
        if let Some((o, site)) = site.and_then(|site| self.proven_recv(recv, &site)) {
            let r = self
                .js_dirty_exits(Opcode::LoadField(a), vec![o], Some(site.claim_ty()), next, None)
                .unwrap();
            // Under TYPES the read is of the field's predicted type: it
            // keeps those tags, and `guard_result` then unboxes without a
            // guard. Without TYPES the claim is guarded at the def.
            let (t, tags) = if site.types {
                (site.claim_ty(), site.load_tags)
            } else {
                (MType::VAL_TOP, TagSet::ALL)
            };
            let r = self.weaken(r, t);
            self.push(r, Ty::Val(tags));
            self.guard_result(site.claim, next, false);
        } else if let Some(site) = site {
            // The predicted layout: guard the receiver's class
            // locally, then load the field (§4.3). A receiver of
            // another layout reads through the IC instead of
            // exiting: a prediction that is wrong for some receivers
            // must not send the rest of the activation to baseline
            // every time. The claim is guarded after the join. The
            // IC arm keeps facts, a kill exiting; where it cannot,
            // it is a fence, and `Obj` slots meet as `ObjHint`.
            // A data read (`getprop.data`) kills nothing; a generic
            // one fences.
            let data = self.data_get_ok(a);
            if !data {
                self.demote_for_generic_arm(1);
            }
            let x = self.boxed(recv);
            let join = self.new_block();
            // Under TYPES the value has the field's predicted tags on the
            // fast path. The IC arm exits after the read if its value has
            // others, so the join keeps them.
            let depth = self.st.len() + 1 - self.frame_len();
            let typed = data && site.types && self.s.depths.at(next) == Some(u32::try_from(depth).unwrap());
            let tags = if typed { site.load_tags } else { TagSet::ALL };
            let jr = self.f.add_param(join, MType::val(tags));
            let generic = self.new_block();
            let o = self.guard_layout_or(x, &site, generic);
            let r = self
                .js_dirty_exits(Opcode::LoadField(a), vec![o], Some(site.claim_ty()), next, None)
                .unwrap();
            let r = self.weaken(r, MType::val(tags));
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: join,
                    args: vec![EdgeArg::Value(r)],
                }],
            );
            self.at(generic);
            let r = if typed {
                let r = self.data_get(a, x);
                self.guard_read_tags(r, tags, next)
            } else if data {
                self.data_get(a, x)
            } else {
                self.js(Opcode::JsGetProp(a), vec![x], MType::VAL_TOP)
            };
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: join,
                    args: vec![EdgeArg::Value(r)],
                }],
            );
            self.at(join);
            self.push(jr, Ty::Val(tags));
            self.guard_result(site.claim, next, false);
        } else {
            let x = self.boxed(recv);
            let r = if self.data_get_ok(a) {
                self.data_get(a, x)
            } else {
                self.js(Opcode::JsGetProp(a), vec![x], MType::VAL_TOP)
            };
            // `Math.<fn>`, for a typed call (`math_call`).
            if self.gname_vals.get(&recv.v).is_some_and(|&g| self.atom_is(g, "Math")) {
                if let Some(m) = math_fn_named(&std::string::String::from_utf16_lossy(self.mm.atoms[a].chars())) {
                    self.math_fns.insert(r, m);
                }
            }
            self.push(r, Ty::Val(TagSet::ALL));
            let claim = self.s.ctx.facts.field_sites.get(&self.site(pc)).copied();
            self.guard_result(claim.unwrap_or_default(), next, false);
        }
        Ok(())
    }

    /// `SetProp` (`strict`: `StrictSetProp`) of `v` into name `a` of
    /// `recv` at `pc` (`next` its successor), the value pushed back: an
    /// element write whose key is a string constant builds this too.
    fn set_prop_op(&mut self, pc: Pc, next: Pc, a: mir::entity::AtomId, recv: Slot, v: Slot, strict: bool) {
        if self.ctor_set(next, a, recv, v) {
            self.repush(v);
            return;
        }
        if self.accessor_set(pc, a, recv, v, strict) {
            self.repush(v);
            return;
        }
        self.store_mask = self.field_claim(pc, a, recv);
        // A field of the predicted layout: a value of its predicted
        // type (statically) keeps TYPES as a typed store; another
        // goes through the IC, whose store keeps the bit by the
        // value's tag or leaves it to the engine, which clears it.
        // A value not statically of the field's type still stores
        // to the slot, as a store without the TYPES claim: its
        // lowering keeps the bit by the value's tag, or leaves the
        // store to the engine, which clears it.
        let vtags = v.ty.tags();
        let site = self
            .typed_site(pc, a)
            .or_else(|| self.hinted_site(recv.v, a))
            .or_else(|| self.named_site(recv, a))
            .map(|mut s| {
            s.types &= vtags.is_nonempty_subset_of(s.store_tags);
            s
        });
        let proven = site.and_then(|site| self.proven_recv(recv, &site));
        // The IC arm of an unproven typed store keeps facts, a kill
        // exiting; where it cannot, it is a fence the two arms meet
        // after: `Obj` slots (and the value, pushed back after it)
        // go in as `ObjHint`.
        let v = if site.is_some() && proven.is_none() {
            self.demote_value_for_generic_arm(v)
        } else {
            v
        };
        match site {
            Some(_) if proven.is_some() => {
                let (mut o, site) = proven.unwrap();
                if !site.types {
                    // Its TYPES claim is not the store's to keep.
                    if let MType::Obj(mut info) = self.f.ty(o) {
                        if let Some(c) = info.layout.as_mut() {
                            c.types = false;
                        }
                        o = self.weaken(o, MType::Obj(info));
                    }
                }
                let mut x = self.boxed_for_field(v, site.store_tags).0;
                if site.types {
                    x = self.weaken(x, MType::val(site.store_tags));
                }
                self.js_dirty_exits(Opcode::StoreField(a), vec![o, x], None, next, Some(v));
            }
            Some(site) => {
                // As for a typed read: another layout's receiver
                // stores through the IC rather than exiting.
                let r = self.boxed(recv);
                let join = self.new_block();
                let generic = self.new_block();
                let o = self.guard_layout_or(r, &site, generic);
                let mut x = self.boxed_for_field(v, site.store_tags).0;
                if site.types {
                    x = self.weaken(x, MType::val(site.store_tags));
                }
                self.js_dirty_exits(Opcode::StoreField(a), vec![o, x], None, next, Some(v));
                self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                self.at(generic);
                let y = self.boxed(v);
                self.set_prop(a, strict, r, y, v);
                self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                self.at(join);
            }
            None => {
                let x = self.boxed(recv);
                let y = self.boxed_for_field(v, self.mask_tags()).0;
                self.set_prop(a, strict, x, y, v);
            }
        }
        self.repush(v);
    }

    fn accessor_get(&mut self, pc: Pc, next: Pc, a: mir::entity::AtomId, recv: Slot) -> bool {
        let Some(target) = self.accessor_site(pc, a, false) else {
            return false;
        };
        let x = self.boxed(recv);
        let own = self.s.ctx.facts.own_getter_sites.contains(&self.site(pc));
        let generic = (!own).then_some(Opcode::JsGetProp(a));
        let r = self.accessor_call(a, None, target, recv, None, vec![x], MType::VAL_TOP, generic);
        self.push(r, Ty::Val(TagSet::ALL));
        let claim = self.s.ctx.facts.field_sites.get(&self.site(pc)).copied();
        self.guard_result(claim.unwrap_or_default(), next, false);
        true
    }

    /// `recv.a = v` at an accessor site: the setter the probe finds
    /// called with `recv` and `v`; any other receiver stores through the
    /// IC. The value stays on the stack.
    fn accessor_set(&mut self, pc: Pc, a: mir::entity::AtomId, recv: Slot, v: Slot, strict: bool) -> bool {
        let Some(target) = self.accessor_site(pc, a, true) else {
            return false;
        };
        let (x, y) = (self.boxed(recv), self.boxed(v));
        self.accessor_call(a, Some(v), target, recv, None, vec![x, y], MType::VAL_TOP, Some(Opcode::JsSetProp(a, strict)));
        true
    }

    /// A generic numeric op or compare (`js`) on `args`, as `prim.*`: an
    /// operand whose conversion would call user code (`valueOf`,
    /// `toString`, `Symbol.toPrimitive` of its own) exits here, before the
    /// op, for baseline to do it; the op's own TypeError or RangeError
    /// takes the throw exit.
    fn prim_or_js(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        let Some(p) = mir::ops::PrimOp::of(&op).filter(|_| PRIM_OPS) else {
            return self.js(op, args, out);
        };
        let ok = self.new_block();
        let r = self.f.add_param(ok, out);
        let fail = self.exit_block(false);
        let err = self.exit_block(true);
        self.term(
            Opcode::Prim(p),
            args,
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
                Self::goto(err),
            ],
        );
        self.at(ok);
        r
    }

    /// `x[k] = y` (`post` the value, left on the stack): with an int32 key,
    /// a set that runs no code (`setelem.data`) where a demotion can exit
    /// after it, a set that would run code exiting here, before the op;
    /// else the generic set.
    fn set_elem(&mut self, strict: bool, x: mir::Value, k: mir::Value, y: mir::Value, post: Slot) {
        let int_key = matches!(self.f.ty(k), MType::Val(v) if v.tags.is_nonempty_subset_of(TagSet::INT32));
        if ELEM_DATA && int_key {
            self.demote_ctors();
            let post = self.renamed(post);
            if let Some(dirty) = self.dirty_exit(None, Some(post)) {
                let ok = self.new_block();
                let fail = self.exit_block(false);
                let err = self.exit_block(true);
                let op = Opcode::SetElemData;
                self.retain_locals(&op);
                let (inst, _) = self.f.add_inst(
                    self.cur,
                    op,
                    vec![x, k, y],
                    &[],
                    vec![Self::goto(ok), dirty, Self::goto(fail), Self::goto(err)],
                );
                self.attach_targets(inst);
                self.live = false;
                self.at(ok);
                return;
            }
        }
        self.js_void_keep(Opcode::JsSetElem(strict), vec![x, k, y], post);
    }

    /// `x[k]` as a data read (`getelem.data`): a read that would run code
    /// or throw exits here, before the op, for baseline to do it; an
    /// engine error takes the throw exit.
    fn get_elem(&mut self, x: mir::Value, k: mir::Value) -> mir::Value {
        // `x[Symbol.species]` is a getter, also in classes that define it.
        let species = self.prop_vals.get(&k).is_some_and(|&name| self.atom_is(name, "species"));
        if !ELEM_DATA || species {
            return self.js(Opcode::JsGetElem, vec![x, k], MType::VAL_TOP);
        }
        let ok = self.new_block();
        let r = self.f.add_param(ok, MType::VAL_TOP);
        let fail = self.exit_block(false);
        let err = self.exit_block(true);
        self.term(
            Opcode::GetElemData,
            vec![x, k],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
                Self::goto(err),
            ],
        );
        self.at(ok);
        r
    }

    /// The evaluation of `iterable[Symbol.iterator]()` at the current pc, which
    /// ends at `end` (`layout::iter_starts`): for an Array, Map or Set, go there
    /// with the new iterator. The builder continues with the ops themselves, for
    /// other iterables.
    fn iter_start(&mut self, end: Pc) {
        let x = self.top();
        if self.args_placeholder == Some(x.v) || self.args_copies.contains(&x.v) {
            return;
        }
        let iterable = self.boxed(x);
        self.iter_op(Opcode::IterStart, vec![iterable], TagSet::OBJECT, end);
    }

    /// `key in recv`, whose operands are popped, before the read of that element
    /// at `read` (`layout::in_elems`). An element of a native object that isn't a
    /// hole is loaded here, for `read` to use. Returns the result.
    fn in_elem(&mut self, read: Pc, key: Slot, recv: Slot) -> Slot {
        let i = self.as_i32(key);
        self.demote_for_generic_arm(1);
        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
        let v = self.f.add_param(ok, MType::VAL_TOP);
        let found = self.f.add_param(join, MType::Bool);
        let elem = self.f.add_param(join, MType::VAL_TOP);
        let to_join = |found, elem| Edge {
            block: join,
            args: vec![EdgeArg::Value(found), EdgeArg::Value(elem)],
        };
        self.term(
            Opcode::LoadElem,
            vec![recv.v, i],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(ok);
        let yes = self.inst(Opcode::ConstBool(true), vec![], Some(MType::Bool));
        self.term(Opcode::Jump, vec![], vec![to_join(yes, v)]);
        self.at(generic);
        let (x, y) = (self.boxed(key), self.boxed(recv));
        let r = self.js(Opcode::JsRt(RtOp::In), vec![x, y], MType::val(TagSet::BOOLEAN));
        let r = self.inst(Opcode::Unbox(UnboxKind::Bool), vec![r], Some(MType::Bool));
        let hole = self.const_val(ConstVal::Hole);
        self.term(Opcode::Jump, vec![], vec![to_join(r, hole)]);
        self.at(join);
        self.in_read.insert(read, elem);
        Slot { v: found, ty: Ty::Bool }
    }

    /// The call of `GetNextMapEntryForIterator` (`map`) or
    /// `GetNextSetEntryForIterator` whose operands are on the stack, which
    /// stores the entry in an array. Here `reads`, the reads of the array's two
    /// elements (`layout::entry_reads`), get the key and value directly, and
    /// the array isn't written, unless the step takes the call.
    fn table_next(&mut self, map: bool, reads: [Vec<Pc>; 2]) {
        self.demote_for_generic_arm(1);
        let vals = self.st.split_off(self.st.len() - 4);
        let vals: Vec<_> = vals.into_iter().map(|x| self.boxed(x)).collect();
        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
        let entry = [self.f.add_param(ok, MType::VAL_TOP), self.f.add_param(ok, MType::VAL_TOP)];
        let done = self.f.add_param(join, MType::VAL_TOP);
        let known = [self.f.add_param(join, MType::VAL_TOP), self.f.add_param(join, MType::VAL_TOP)];
        let to_join = |done, [k, v]: [mir::Value; 2]| Edge {
            block: join,
            args: [done, k, v].map(EdgeArg::Value).to_vec(),
        };
        self.term(
            Opcode::TableNext(map),
            vec![vals[2]],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0), EdgeArg::Out(1)],
                },
                Self::goto(generic),
            ],
        );
        self.at(ok);
        let no = self.const_val(ConstVal::Bool(false));
        self.term(Opcode::Jump, vec![], vec![to_join(no, entry)]);
        self.at(generic);
        let r = self.js(Opcode::CallIntrinsic, vals, MType::VAL_TOP);
        let hole = self.const_val(ConstVal::Hole);
        self.term(Opcode::Jump, vec![], vec![to_join(r, [hole, hole])]);
        self.at(join);
        self.entry_end = reads.iter().flatten().max().copied();
        for (pcs, v) in reads.into_iter().zip(known) {
            self.in_read.extend(pcs.into_iter().map(|pc| (pc, v)));
        }
        self.push(done, Ty::Val(TagSet::ALL));
    }

    /// `x[k]` where `elem` is that element or a hole, which reads it with
    /// `get_elem`.
    fn elem_or_get(&mut self, elem: mir::Value, x: mir::Value, k: mir::Value) -> mir::Value {
        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
        let v = self.f.add_param(ok, MType::val(TagSet::JS));
        let result = self.f.add_param(join, MType::VAL_TOP);
        let to_join = |v| Edge {
            block: join,
            args: vec![EdgeArg::Value(v)],
        };
        self.term(
            Opcode::GuardTags(TagSet::JS),
            vec![elem],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(ok);
        self.term(Opcode::Jump, vec![], vec![to_join(v)]);
        self.at(generic);
        let r = self.get_elem(x, k);
        self.term(Opcode::Jump, vec![], vec![to_join(r)]);
        self.at(join);
        result
    }

    /// Before the call at this pc of `next`, whose operands are on top of the stack
    /// (`layout::iter_steps`, `layout::destructuring_steps`): for a built-in
    /// iterator, `then` continues with the next value instead, and at the end of the
    /// iteration with none if `done` is given. The operands are popped for it.
    /// Otherwise go on to the call.
    fn iter_step(&mut self, done: Option<Pc>, then: impl Fn(&mut Self, Option<mir::Value>)) {
        let site = self.site(self.pc);
        let n = self.st.len();
        let (next, iter) = (self.st[n - 2], self.st[n - 1]);
        if matches!(next.ty, Ty::Fn(_)) || !self.s.ctx.facts.scripted_targets(site).is_empty() {
            return;
        }
        let vals = vec![self.boxed(next), self.boxed(iter)];
        let (ok, end, fail) = (self.new_block(), self.new_block(), self.new_block());
        let r = self.f.add_param(ok, MType::VAL_TOP);
        let err = self.exit_block(true);
        let value = Edge {
            block: ok,
            args: vec![EdgeArg::Out(0)],
        };
        let edges = vec![value, Self::goto(fail), Self::goto(err), Self::goto(end)];
        self.term(Opcode::IterStep, vals, edges);
        let saved = self.st.clone();
        self.at(ok);
        self.st.truncate(n - 2);
        then(self, Some(r));
        self.st = saved.clone();
        self.at(end);
        if done.is_some() {
            self.st.truncate(n - 2);
            then(self, None);
            self.st = saved;
        } else {
            self.term(Opcode::Jump, vec![], vec![Self::goto(fail)]);
        }
        self.at(fail);
    }

    /// At the start of a spread, with the iterable on top of the stack: the elements
    /// of an array whose iteration is unmodified are added without an iterator. The
    /// builder continues with the iteration, for other values.
    fn spread(&mut self, s: layout::Spread) {
        let x = self.top();
        if self.args_placeholder == Some(x.v) || self.args_copies.contains(&x.v) {
            return;
        }
        // Adding the elements is a fence on one of two arms.
        self.demote_objs();
        let x = self.boxed(self.top());
        let packed = self.inst(Opcode::IterOptimizable, vec![x], Some(MType::Bool));
        let (bulk, iterate) = (self.new_block(), self.new_block());
        self.term(Opcode::Br, vec![packed], vec![Self::goto(bulk), Self::goto(iterate)]);
        let saved = self.st.clone();
        self.at(bulk);
        self.pop();
        let (array, index) = if s.new_array {
            let v = self.js_fence(Opcode::JsRt(RtOp::NewArray(0)), vec![], MType::val(TagSet::OBJECT));
            (v, self.const_val(ConstVal::Int32(0)))
        } else {
            let index = self.pop();
            let array = self.pop();
            (self.boxed(array), self.boxed(index))
        };
        let n = self.js_static(Opcode::ArrayAppend, vec![array, index, x], MType::val(TagSet::INT32));
        let n = self.inst(Opcode::Unbox(UnboxKind::I32), vec![n], Some(MType::I32_TOP));
        self.push(array, Ty::Val(TagSet::OBJECT));
        self.push(n, Ty::I32);
        self.jump_to(s.end, Some(self.pc));
        self.st = saved;
        self.at(iterate);
    }

    fn push_undefined(&mut self) {
        let v = self.const_val(ConstVal::Undefined);
        self.push(v, Ty::Val(TagSet::prims(PRIM_UNDEFINED)));
    }

    /// Do `op` with the topmost operands `vals`, and go to `end` with its result
    /// in their place. The builder continues where it fails, with the operands.
    fn iter_op(&mut self, op: Opcode, vals: Vec<mir::Value>, tags: TagSet, end: Pc) {
        let base = self.st.len() - vals.len();
        let (ok, fail) = (self.new_block(), self.new_block());
        let r = self.f.add_param(ok, MType::val(tags));
        let err = self.exit_block(true);
        self.term(
            op,
            vals,
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
                Self::goto(err),
            ],
        );
        self.at(ok);
        let saved = self.st.clone();
        self.st.truncate(base);
        self.push(r, Ty::Val(tags));
        self.jump_to(end, Some(self.pc));
        self.st = saved;
        self.at(fail);
    }

    /// Whether a by-name read of `a` can be `getprop.data`: no getter the
    /// analysis knows of has its name (`getter_names`), so a lookup that
    /// would run code is rare, and exits.
    fn data_get_ok(&self, a: mir::entity::AtomId) -> bool {
        DATA_GETS
            && self.s.names.is_some_and(|ns| {
                ns.lookup(self.mm.atoms[a].chars())
                    .is_none_or(|n| !self.s.ctx.facts.getter_names.contains(&n))
            })
    }

    /// The value class of the property read at `pc`, whose result is on top
    /// of the stack, hinted.
    fn hint_class(&mut self, pc: Pc) {
        if let Some(&(lo, hi)) = self.s.ctx.facts.field_cls_sites.get(&self.site(pc)) {
            if lo == hi {
                let v = self.top().v;
                self.val_cls.insert(v, lo.get());
            }
        }
    }

    /// The path cell of the read at `pc`, the last one of the path `names`. None
    /// if the read isn't of a path from a global (`path_sites_in`), has a
    /// predicted layout, or if some name may be an accessor's.
    fn path_cell(&mut self, pc: Pc, names: &[mir::entity::AtomId]) -> Option<u32> {
        let cell = *self.s.ctx.path_sites_in.get(&self.site(pc))?;
        let ok = PATH_CELLS
            && names.len() <= mir::ops::PATH_NAMES_MAX
            && names.iter().all(|&a| self.data_get_ok(a))
            && self.typed_site(pc, *names.last()?).is_none();
        ok.then_some(cell)
    }

    /// Reads the path `names` from the binding in row `root` through `cell`
    /// (`path.load`). Goes on with the miss, whose value must be passed to the
    /// returned block, the start of what follows.
    fn path_load(&mut self, cell: u32, root: u32, names: &[mir::entity::AtomId]) -> (mir::Block, mir::Value) {
        let mut path = [None; mir::ops::PATH_NAMES_MAX];
        for (p, &a) in path.iter_mut().zip(names) {
            *p = Some(a);
        }
        let (miss, join) = (self.new_block(), self.new_block());
        let result = self.f.add_param(join, MType::VAL_TOP);
        self.term(
            Opcode::PathLoad { cell, root, names: path },
            vec![],
            vec![
                Edge {
                    block: join,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(miss),
            ],
        );
        self.at(miss);
        (join, result)
    }

    /// After both arms of a `path_load`: pushes the value of the read at `pc`.
    fn push_path(&mut self, pc: Pc, root: u32, names: Vec<mir::entity::AtomId>, join: mir::Block, value: mir::Value) {
        self.at(join);
        self.exit_blk = None;
        self.throw_blk = None;
        self.push(value, Ty::Val(TagSet::ALL));
        self.hint_class(pc);
        let next = pc + JSOp::GetProp.len();
        self.next_pc = Some(next);
        let claim = self.s.ctx.facts.field_sites.get(&self.site(pc)).copied();
        self.guard_result(claim.unwrap_or_default(), next, false);
        self.path_vals.insert(self.top().v, (root, names));
    }

    /// At `ops[0]`, a `GetGName`: if the `GetProp`s after it read a path with a
    /// cell, builds them all as one read. Returns how many `GetProp`s it built.
    fn gname_path(&mut self, ops: &[Op]) -> R<usize> {
        let index = self.s.imms(ops[0].pc).next_uint32().unwrap();
        let Some(&root) = self.s.syn_bids.get(&index).filter(|_| TYPED_GNAMES && !self.s.fused.contains_key(&index)) else {
            return Ok(0);
        };
        let gets: Vec<Pc> = ops[1..]
            .iter()
            .take(mir::ops::PATH_NAMES_MAX)
            .take_while(|o| o.op == JSOp::GetProp && !self.s.leaders.contains(&o.pc))
            .map(|o| o.pc)
            .collect();
        let Some(&last) = gets.last() else { return Ok(0) };
        let names = gets
            .iter()
            .map(|&pc| self.atom(self.s.imms(pc).next_uint32().unwrap()))
            .collect::<R<Vec<_>>>()?;
        let Some(cell) = self.path_cell(last, &names) else { return Ok(0) };
        let (join, value) = self.path_load(cell, root, &names);
        self.op(JSOp::GetGName)?;
        for (&pc, &a) in gets.iter().zip(&names) {
            self.pc = pc;
            self.f.cur_pc = pc.get() + 1;
            self.pre = self.st.clone();
            self.renames.clear();
            self.exit_blk = None;
            self.throw_blk = None;
            let x = self.pop();
            let x = self.boxed(x);
            let v = self.data_get(a, x);
            self.push(v, Ty::Val(TagSet::ALL));
        }
        let v = self.pop().v;
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(v)],
            }],
        );
        self.push_path(last, root, names, join, value);
        Ok(gets.len())
    }

    /// `x.a` as a data read (`getprop.data`, MIR-MEMORY.md §9): ok with
    /// the value; a lookup that would run code or throw exits here, before
    /// the op, for baseline to do it.
    fn data_get(&mut self, a: mir::entity::AtomId, x: mir::Value) -> mir::Value {
        self.data_get_op(Opcode::GetPropData(a), x)
    }

    fn data_get_op(&mut self, op: Opcode, x: mir::Value) -> mir::Value {
        let ok = self.new_block();
        let r = self.f.add_param(ok, MType::VAL_TOP);
        let exit = self.exit_block(false);
        self.term(
            op,
            vec![x],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(exit),
            ],
        );
        self.at(ok);
        r
    }

    /// The value `r` just read, not yet on the stack, with tags `tags`, or
    /// an exit at `next` with it on the stack.
    fn guard_read_tags(&mut self, r: mir::Value, tags: TagSet, next: Pc) -> mir::Value {
        if tags == TagSet::ALL {
            return r;
        }
        let mut st = self.st.clone();
        st.push(Slot { v: r, ty: Ty::Val(TagSet::ALL) });
        let saved = (self.cur, self.live);
        let fail = self.new_block();
        self.at(fail);
        let ops = self.exit_operands(next, &st);
        let op = self.exit_op(next, false);
        self.term(op, ops, vec![]);
        (self.cur, self.live) = saved;
        let ok = self.new_block();
        let p = self.f.add_param(ok, MType::val(tags));
        self.term(
            Opcode::GuardTags(tags),
            vec![r],
            vec![
                Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(ok);
        p
    }

    /// `x.a = y` (`post` the value, left on the stack) through the IC: a
    /// set that runs no code (`setprop.data`, MIR-MEMORY.md §9) where no
    /// known setter has the name and a demotion can exit after it, a set
    /// that would run code exiting here, before the op, for baseline to
    /// do it; else the generic set.
    fn set_prop(&mut self, a: mir::entity::AtomId, strict: bool, x: mir::Value, y: mir::Value, post: Slot) {
        if self.data_get_ok(a) {
            self.demote_ctors();
            let post = self.renamed(post);
            if let Some(dirty) = self.dirty_exit(None, Some(post)) {
                let ok = self.new_block();
                let fail = self.exit_block(false);
                let err = self.exit_block(true);
                self.retain_locals(&Opcode::SetPropData(a));
                let (inst, _) = self.f.add_inst(
                    self.cur,
                    Opcode::SetPropData(a),
                    vec![x, y],
                    &[],
                    vec![Self::goto(ok), dirty, Self::goto(fail), Self::goto(err)],
                );
                self.attach_targets(inst);
                self.live = false;
                self.at(ok);
                return;
            }
        }
        self.js_void_keep(Opcode::JsSetProp(a, strict), vec![x, y], post);
    }

    /// The probe-and-call diamond of `accessor_get`/`accessor_set`:
    /// `vals` the receiver `recv` (and the value, `set`, if it's a setter);
    /// `generic` the IC op on a miss, or `None` to exit then. For `super.a`, the
    /// accessor is that of `base`, which is the last operand of `generic`.
    /// A getter's result, or (for a setter) the call's, unused.
    fn accessor_call(
        &mut self,
        a: mir::entity::AtomId,
        set: Option<Slot>,
        target: Option<ScriptId>,
        recv: Slot,
        base: Option<mir::Value>,
        vals: Vec<mir::Value>,
        out: MType,
        generic: Option<Opcode>,
    ) -> mir::Value {
        // The accessor, built for a receiver of a proven type.
        let this_obj = match recv.ty {
            Ty::Obj(keys, t, sl) if TYPED_THIS => Some((keys.lo.get(), keys.hi.get(), t, sl)),
            _ => None,
        };
        self.argc = u32::try_from(vals.len() - 1).ok();
        let inlined = self.admit(target.as_slice(), false, false, &|s, k, ictx| s.callee_ctx(k, &[], None, this_obj, ictx));
        // Arms that fence meet at `join`: `Obj` slots go in as `ObjHint`.
        if inlined.iter().flatten().any(|(_, c)| c.fenced) {
            self.demote_objs();
        }
        self.demote_for_generic_arm(1);
        let set = set.map(|v| self.renamed(v));
        let join = self.new_block();
        let jr = self.f.add_param(join, out);
        let hit = self.new_block();
        let miss = if generic.is_some() { self.new_block() } else { self.exit_block(false) };
        let callee = self.f.add_param(hit, MType::val(TagSet::OBJECT));
        self.term(
            Opcode::AccessorProbe(a, set.is_some()),
            vec![base.unwrap_or(vals[0])],
            vec![
                Edge {
                    block: hit,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(miss),
            ],
        );
        self.at(hit);
        let mut call = vec![callee];
        call.extend(&vals);
        self.likely_targets = match target {
            Some(k) if DIRECT_CALLS && self.s.direct_ok(k) => vec![k],
            _ => vec![],
        };
        let r = if let Some(targets) = inlined {
            let r = self.inline_call_as(&targets, &call, None, this_obj.map(|_| recv.v), false, set);
            if set.is_some() {
                vals[1]
            } else {
                r
            }
        } else if set.is_some() {
            // The stack after the op holds the stored value, not the
            // setter's result.
            self.js_void_keep(Opcode::Call, call, Slot { v: vals[1], ty: Ty::Val(TagSet::ALL) });
            vals[1]
        } else {
            self.js(Opcode::Call, call, out)
        };
        self.likely_targets.clear();
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(r)],
            }],
        );
        let Some(generic) = generic else {
            self.at(join);
            return jr;
        };
        self.at(miss);
        let r = if set.is_some() {
            self.js_void_keep(generic, vals.clone(), Slot { v: vals[1], ty: Ty::Val(TagSet::ALL) });
            vals[1]
        } else {
            let vals = vals.into_iter().chain(base).collect();
            self.js(generic, vals, out)
        };
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(r)],
            }],
        );
        self.at(join);
        jr
    }

    /// A field of a receiver proven with TYPES whose layouts all type it
    /// but predict no slot for it (added outside the constructors): read
    /// or written through an IC for the slot, of its predicted type.
    /// Registered in the module's layouts as a named field.
    fn named_site(&mut self, recv: Slot, name: mir::entity::AtomId) -> Option<TypedSite> {
        let Ty::Obj(keys, true, _) = recv.ty else { return None };
        let n = self.s.names?.lookup(self.mm.atoms[name].chars())?;
        let (lo, hi) = (keys.lo.get(), keys.hi.get());
        let mut masks = vec![];
        for k in lo..=hi {
            if self.s.layout_field(k, n).is_some() {
                return None;
            }
            let c = *self.s.ctx.layout_field_types_in.get(&crate::ids::LayoutKey::new(k).stamp())?.get(&n)?;
            if c.is_none() {
                return None;
            }
            masks.push(claim_tags(c));
        }
        for (i, k) in (lo..=hi).enumerate() {
            let def = mir::module::FieldDef {
                name,
                claim: MType::val(masks[i]),
            };
            let l = self.mm.layouts.entry(crate::ids::LayoutKey::new(k)).or_default();
            if l.field(name).is_some() {
                return None;
            }
            match l.named_field(name) {
                None => l.named.push(def),
                Some(f) if *f == def => {}
                Some(_) => return None,
            }
        }
        Some(TypedSite {
            lo,
            hi,
            types: true,
            claim: crate::facts::Claim::NONE,
            load_tags: masks.iter().fold(TagSet::NONE, |a, &m| a.union(m)),
            store_tags: masks.iter().fold(TagSet::ALL, |a, &m| a.intersect(m)),
            slotted: false,
        })
    }

    fn site_for(
        &mut self,
        lo: u32,
        hi: u32,
        slot: u32,
        claim_in: crate::facts::Claim,
        shallow_possible: bool,
        name: mir::entity::AtomId,
    ) -> Option<TypedSite> {
        // TYPES (§4.6): each layout's predicted type for the field, where
        // the receivers can carry the bit and every layout predicts one.
        let n = self.s.names.and_then(|ns| ns.lookup(self.mm.atoms[name].chars()));
        let masks: Vec<TagSet> = (lo..=hi)
            .filter_map(|k| {
                let c = *self.s.ctx.layout_field_types_in.get(&crate::ids::LayoutKey::new(k).stamp())?.get(&n?)?;
                (!c.is_none()).then(|| claim_tags(c))
            })
            .collect();
        let types = shallow_possible && masks.len() == (hi - lo + 1) as usize;
        let load_tags = masks.iter().fold(TagSet::NONE, |a, &m| a.union(m));
        let store_tags = masks.iter().fold(TagSet::ALL, |a, &m| a.intersect(m));
        let site = TypedSite {
            lo,
            hi,
            types,
            claim: claim_in,
            load_tags,
            store_tags,
            slotted: true,
        };
        let slot = usize::try_from(slot).unwrap();
        for (i, k) in (site.lo..=site.hi).enumerate() {
            let claim = if types { MType::val(masks[i]) } else { MType::VAL_TOP };
            let l = self
                .mm
                .layouts
                .entry(crate::ids::LayoutKey::new(k))
                .or_default();
            if l.fields.len() <= slot {
                l.fields.resize(slot + 1, None);
            }
            match &l.fields[slot] {
                None => {
                    l.fields[slot] = Some(mir::module::FieldDef { name, claim });
                }
                Some(f) if f.name == name && f.claim == claim => {}
                Some(_) => return None,
            }
        }
        Some(site)
    }

    /// `recv.a` at a predicted-method site (`method_sites`), the read before
    /// `next`: on a receiver of the site's layouts, CLOSED (no own property
    /// outside the row, which lacks the name), the function its method
    /// cell holds for the receiver's prototype (`method.load`); else
    /// through the IC, whose value must be a function of the predicted
    /// script or the read exits after it. The result is typed that
    /// function either way, so a call through it needs no callee guard.
    ///
    /// Where the method's own `this` claim (its entry guard) covers the
    /// site's layouts, the receiver is guarded to it first, exiting before
    /// the read on a receiver of another layout (one the method's guard
    /// would refuse): its copies (the call's `this`) are then of that type,
    /// and the method, inlined, is built for it, with no guard of its own.
    /// This isn't done in a script that constructors call on their `this`
    /// (`unfinished_receivers`), since it would exit on each of those calls.
    fn method_get(&mut self, next: Pc, a: mir::entity::AtomId, recv: Slot) -> bool {
        let Some(&ms) = self.s.ctx.method_sites_in.get(&self.site(self.pc)).filter(|_| METHOD_LOADS) else {
            return false;
        };
        // The IC arm exits after the read, with its value pushed.
        let depth = self.st.len() + 1 - self.frame_len();
        if self.s.depths.at(next) != Some(u32::try_from(depth).unwrap()) {
            return false;
        }
        let k = ms.script;
        self.mm.script_addrs.insert(k, ms.script_addr);
        let fobj = MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k))));
        let ft = mir::ops::box_type(&fobj).expect("an object boxes");
        let keys = KeyRange {
            lo: crate::ids::LayoutKey::new(ms.layout_id),
            hi: crate::ids::LayoutKey::new(ms.hi_layout_id),
        };
        let types = (ms.layout_id..=ms.hi_layout_id).all(|kk| self.s.types_bit(kk) != 0);
        let typed_recv = TYPED_THIS
            && self
                .s
                .ctx
                .facts
                .this_layouts
                .get(&k)
                .is_some_and(|&(lo, hi)| KeyRange { lo, hi }.contains(&keys))
            && !self.s.ctx.facts.unfinished_receivers.contains(&self.s.sid);
        let data = self.data_get_ok(a);
        if !data {
            self.demote_for_generic_arm(1);
        }
        let x = self.boxed(recv);
        let join = self.new_block();
        let jr = self.f.add_param(join, ft);
        let generic = self.new_block();
        // The receiver, of the site's layouts: of the method's claim, or
        // exiting here; else any other reads through the IC.
        let (gt, gs, miss) = if typed_recv {
            (types, true, self.exit_block(false))
        } else {
            (false, false, generic)
        };
        let ob = self.new_block();
        let o = self.f.add_param(ob, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![x],
            vec![
                Edge {
                    block: ob,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(miss),
            ],
        );
        self.at(ob);
        let rty = Ty::Obj(keys, gt, gs);
        let lb = self.new_block();
        let lo = self.f.add_param(lb, rty.mir());
        self.term(
            Opcode::GuardLayout {
                keys,
                types: gt,
                slots: gs,
                closed: false,
            },
            vec![o],
            vec![
                Edge {
                    block: lb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(miss),
            ],
        );
        self.at(lb);
        if typed_recv {
            // The receiver's copies on the operand stack (the call's
            // `this`) are this object, of this type, known as boxed as `x`;
            // the frame's (a local's) stay as they are, boxed.
            let base = self.frame_len();
            for s in self.st[base..].iter_mut() {
                if s.v == recv.v {
                    *s = Slot { v: lo, ty: rty };
                }
            }
            self.boxed_as.insert(lo, x);
        }
        // The cell's arm (`method.load` tests CLOSED itself).
        let mb = self.new_block();
        let mv = self.f.add_param(mb, fobj);
        self.term(
            Opcode::MethodLoad {
                cell: ms.cell_addr,
                atom: a,
                script: k,
            },
            vec![lo],
            vec![
                Edge {
                    block: mb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(mb);
        let bv = self.inst(Opcode::Box, vec![mv], Some(ft));
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(bv)],
            }],
        );
        // The IC's arm, its value the predicted function or an exit.
        self.at(generic);
        let r = if data {
            self.data_get(a, x)
        } else {
            self.js(Opcode::JsGetProp(a), vec![x], MType::VAL_TOP)
        };
        let mut st = self.st.clone();
        st.push(Slot {
            v: r,
            ty: Ty::Val(TagSet::ALL),
        });
        let saved = (self.cur, self.live);
        let fail = self.new_block();
        self.at(fail);
        let ops = self.exit_operands(next, &st);
        let eop = self.exit_op(next, false);
        self.term(eop, ops, vec![]);
        (self.cur, self.live) = saved;
        let gb = self.new_block();
        let go = self.f.add_param(gb, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![r],
            vec![
                Edge {
                    block: gb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(gb);
        let sb = self.new_block();
        let so = self.f.add_param(sb, fobj);
        self.term(
            Opcode::GuardScript(k),
            vec![go],
            vec![
                Edge {
                    block: sb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(sb);
        let bv = self.inst(Opcode::Box, vec![so], Some(ft));
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(bv)],
            }],
        );
        self.at(join);
        self.push(jr, Ty::Fn(k));
        true
    }

    /// Guard boxed receiver `x` to an object of the site's layouts (§4.3):
    /// an object tag test, then the stamp compare, branching to `fallback`
    /// (no params) when either fails.
    fn guard_layout_or(&mut self, x: mir::Value, site: &TypedSite, fallback: mir::Block) -> mir::Value {
        let ob = self.new_block();
        let o = self.f.add_param(ob, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![x],
            vec![
                Edge {
                    block: ob,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fallback),
            ],
        );
        self.at(ob);
        let keys = KeyRange {
            lo: crate::ids::LayoutKey::new(site.lo),
            hi: crate::ids::LayoutKey::new(site.hi),
        };
        let t = MType::Obj(ObjInfo {
            layout: Some(LayoutClaim {
                keys,
                types: site.types,
                slots: site.slotted,
                closed: false,
                state: LayoutState::Published,
            }),
            ..ObjInfo::TOP
        });
        let lb = self.new_block();
        let lo = self.f.add_param(lb, t);
        self.term(
            Opcode::GuardLayout {
                keys,
                types: site.types,
                slots: site.slotted,
                closed: false,
            },
            vec![o],
            vec![
                Edge {
                    block: lb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fallback),
            ],
        );
        self.at(lb);
        lo
    }

    /// A generic op with a static kill (`ok`, `err`): the builder attaches
    /// its prediction witness (§4.5), which for a generic op is "may kill
    /// anything".
    fn js_static(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        let ok = self.new_block();
        let p = self.f.add_param(ok, out);
        let err = self.exit_block(true);
        let mut succs = vec![
            Edge {
                block: ok,
                args: vec![EdgeArg::Out(0)],
            },
            Self::goto(err),
        ];
        self.retain_locals(&op);
        self.fence_params(&op, &args, &mut succs);
        let (inst, _) = self.f.add_inst(self.cur, op, args, &[], succs);
        self.f.witnesses[inst] = Some(mir::func::Witness {
            may_kill: mir::types::KillPattern::ALL,
        });
        self.live = false;
        self.at(ok);
        p
    }

    /// A generic op with no output: both success edges continue; an
    /// exception goes to the op's throw block.
    /// A typed field access (`load_field`/`store_field`) whose `ok_dirty`
    /// edge (its IC arm reported dirt: a SLOTS miss) exits at `next`, the
    /// successor pc, with `post` on the stack (the op has happened). The
    /// clean path then keeps every fact, so the accesses after it fold
    /// their guards (§4.2). Returns the result, if `out`. Without a stack
    /// depth at `next`, both edges continue, as `js` has them.
    fn js_dirty_exits(
        &mut self,
        op: Opcode,
        args: Vec<mir::Value>,
        out: Option<MType>,
        next: Pc,
        post: Option<Slot>,
    ) -> Option<mir::Value> {
        debug_assert_eq!(self.next_pc, Some(next));
        let dirty = if DIRTY_EXITS { self.dirty_exit(out, post) } else { None };
        let Some(dirty) = dirty else {
            // Nowhere to exit to: a fence.
            return match out {
                Some(t) => Some(self.js_fence(op, args, t)),
                None => {
                    self.js_void(op, args);
                    None
                }
            };
        };
        let ok = self.new_block();
        let p = out.map(|t| self.f.add_param(ok, t));
        let clean = Edge {
            block: ok,
            args: p.map(|_| vec![EdgeArg::Out(0)]).unwrap_or_default(),
        };
        let err = self.exit_block(true);
        // Not `term`: the clean edge is no fence.
        self.retain_locals(&op);
        let (inst, _) = self.f.add_inst(self.cur, op, args, &[], vec![clean, dirty, Self::goto(err)]);
        self.attach_targets(inst);
        self.live = false;
        self.at(ok);
        p
    }

    /// `js_void` for an op that leaves `post` on the stack (a store's
    /// value), keeping facts on its clean edge (`js_keep`).
    fn js_void_keep(&mut self, op: Opcode, args: Vec<mir::Value>, post: Slot) {
        if self.js_keep(op, args.clone(), None, Some(post)).is_none() {
            self.js_void(op, args);
        }
    }

    /// A generic op that keeps the frame's proven layouts on its clean
    /// edge (the epoch keep: the lowering takes `ok_clean` when the
    /// stamp epoch did not move across the op's helper, so no class word
    /// was demoted), but no `Ctor` slot (`Opcode::kill_on`), its dirty edge
    /// exiting at the next pc with the op's result (`out`) or the value it
    /// leaves (`post`). Returns `None` if there is nothing to keep or the stack
    /// at the next pc isn't this op's result. The caller then fences.
    fn js_keep(
        &mut self,
        op: Opcode,
        args: Vec<mir::Value>,
        out: Option<MType>,
        post: Option<Slot>,
    ) -> Option<Option<mir::Value>> {
        use mir::ops::KillSite;
        // A callee built for inlining keeps with no `Obj` of its own: its
        // caller's facts ride on its every kill exiting.
        if self.s.inline_depth == 0 && !self.st.iter().chain(&self.pre).any(|x| matches!(x.ty, Ty::Obj(..))) {
            return None;
        }
        let tys: Vec<MType> = args.iter().map(|&v| self.f.ty(v)).collect();
        let fx = mir::ops::effects(&op, &tys, &self.mm);
        if op.kill_site(&fx) != KillSite::DirtyEdge {
            return None;
        }
        self.demote_unstable();
        let post = post.map(|x| self.renamed(x));
        let dirty = self.dirty_exit(out, post)?;
        let ok = self.new_block();
        let p = out.map(|t| self.f.add_param(ok, t));
        let clean = Edge {
            block: ok,
            args: p.map(|_| vec![EdgeArg::Out(0)]).unwrap_or_default(),
        };
        let err = self.exit_block(true);
        self.retain_locals(&op);
        let (inst, _) = self.f.add_inst(self.cur, op, args, &[], vec![clean, dirty, Self::goto(err)]);
        self.attach_targets(inst);
        self.live = false;
        self.at(ok);
        Some(p)
    }

    /// Whether a kill here can exit at the next pc (`dirty_exit`), with
    /// `results` values there on top of the frame as it is now.
    fn keepable(&self, results: usize) -> bool {
        KEEP_ON_CLEAN
            && self
                .next_pc
                .and_then(|next| self.s.depths.at(next))
                .is_some_and(|d| d as usize == self.st.len() - self.frame_len() + results)
    }

    /// The dirty edge of a kill that keeps facts on its clean one: an exit
    /// at the next pc with the frame as it is now plus the op's result
    /// (`out`, the edge's `Out(0)`) or the value it leaves (`post`). `Obj`
    /// slots reach it through weaker params, or, for an inline splice
    /// (`weakened`), as weakened copies made here: the callee's dirty
    /// exits name the edge's args in blocks after the kill, where no fact
    /// may be live. `None` where there is no such exit (`keepable`).
    fn dirty_exit(&mut self, out: Option<MType>, post: Option<Slot>) -> Option<Edge> {
        self.dirty_exit_as(out, post, false)
    }

    fn dirty_exit_as(&mut self, out: Option<MType>, post: Option<Slot>, weakened: bool) -> Option<Edge> {
        if !self.keepable(usize::from(post.is_some() || out.is_some())) {
            return None;
        }
        let next = self.next_pc?;
        let out_ty = match out {
            None => None,
            Some(MType::Bool) => Some(Ty::Bool),
            Some(MType::Val(v)) => Some(Ty::Val(v.tags)),
            Some(_) => return None,
        };
        let olds: Vec<Slot> = self.st.iter().chain(&post).copied().collect();
        let mut copies: Vec<(mir::Value, mir::Value)> = vec![];
        if weakened {
            for x in &olds {
                if matches!(x.ty, Ty::Obj(..) | Ty::Ctor(..)) && !copies.iter().any(|&(v, _)| v == x.v) {
                    let w = self.weaken(x.v, MType::OBJ_TOP);
                    copies.push((x.v, w));
                }
            }
        }
        let saved = (self.cur, self.live);
        let b = self.new_block();
        let dp = out.map(|t| self.f.add_param(b, t));
        let mut objs: Vec<(mir::Value, mir::Value)> = vec![];
        for x in &olds {
            if matches!(x.ty, Ty::Obj(..) | Ty::Ctor(..)) && !objs.iter().any(|&(v, _)| v == x.v) {
                let p = match copies.iter().find(|&&(v, _)| v == x.v) {
                    Some(&(_, w)) => w,
                    None => self.f.add_param(b, MType::OBJ_TOP),
                };
                objs.push((x.v, p));
            }
        }
        self.at(b);
        let weaker = |x: Slot, objs: &[(mir::Value, mir::Value)]| match (x.ty, objs.iter().find(|&&(v, _)| v == x.v)) {
            (Ty::Obj(k, ..), Some(&(_, p))) => Slot {
                v: p,
                ty: Ty::ObjHint(k),
            },
            // The block only exits, which boxes it.
            (Ty::Ctor(k, ..), Some(&(_, p))) => Slot {
                v: p,
                ty: Ty::ObjHint(KeyRange::one(crate::ids::LayoutKey::new(k))),
            },
            _ => x,
        };
        let mut st: Vec<Slot> = self.st.iter().map(|&x| weaker(x, &objs)).collect();
        match (dp, post) {
            (Some(v), _) => st.push(Slot {
                v,
                ty: out_ty.unwrap(),
            }),
            (None, Some(x)) => st.push(weaker(x, &objs)),
            (None, None) => {}
        }
        let ops = self.exit_operands(next, &st);
        let eop = self.exit_op(next, false);
        self.term(eop, ops, vec![]);
        (self.cur, self.live) = saved;
        let mut dargs: Vec<EdgeArg> = dp.map(|_| vec![EdgeArg::Out(0)]).unwrap_or_default();
        if !weakened {
            dargs.extend(objs.iter().map(|&(v, _)| EdgeArg::Value(v)));
        }
        Some(Edge { block: b, args: dargs })
    }

    fn js_void(&mut self, op: Opcode, args: Vec<mir::Value>) {
        let ok = self.new_block();
        let err = self.exit_block(true);
        self.term(
            op,
            args,
            vec![Self::goto(ok), Self::goto(ok), Self::goto(err)],
        );
        self.at(ok);
    }

    /// The type of a boxed function of script `k` (`direct_ok`) that is known to
    /// be compiled: a call of it needs no guard. Records the script's address.
    fn checked_fn(&mut self, k: ScriptId) -> MType {
        self.record_script(k);
        let f = MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k))));
        mir::ops::box_type(&f).expect("an object boxes")
    }

    /// Check the closures among the call operands `operands` (callee, `this`,
    /// arguments) for which `callee` has a formal of a `checked_fn` type, and
    /// replace them with values of that type. Branches to `miss` if a check
    /// fails.
    ///
    /// A callee with a loop usually calls its closure in the loop, where a
    /// guard would run on every iteration.
    fn check_closures(&mut self, callee: &super::inline::Callee, operands: &mut [mir::Value], miss: mir::Block) {
        let Some(root) = callee.f.roots.iter().find(|r| matches!(r.kind, RootKind::Entry)) else {
            return;
        };
        let formals = callee.f.frame.formals as usize;
        for i in 2..2 + formals {
            let t = callee.f.values[callee.f.blocks[root.block].params[i]].ty;
            let MType::Val(mir::types::VSet { obj: ObjInfo { kind: ObjKind::Function(Some(k)), .. }, .. }) = t else {
                continue;
            };
            if mir::types::is_subtype(&self.f.values[operands[i]].ty, &t) {
                continue;
            }
            let ft = self.checked_fn(k);
            let (unboxed, checked) = (self.new_block(), self.new_block());
            let o = self.f.add_param(unboxed, MType::OBJ_TOP);
            let ok = |block| Edge {
                block,
                args: vec![EdgeArg::Out(0)],
            };
            self.term(Opcode::GuardUnbox(UnboxKind::Obj), vec![operands[i]], vec![ok(unboxed), Self::goto(miss)]);
            self.at(unboxed);
            let f = self.f.add_param(checked, MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k)))));
            self.term(Opcode::GuardScript(k), vec![o], vec![ok(checked), Self::goto(miss)]);
            self.at(checked);
            operands[i] = self.inst(Opcode::Box, vec![f], Some(ft));
        }
    }

    /// A call whose predicted targets are inlined (§5.5): the callee
    /// guarded to each target's script in turn, each target's MIR spliced
    /// in on its hit; the ordinary call when none matches. Returns the
    /// result, at the continuation. With `this_raw` (an object under
    /// construction, `ctor_pass`, where `this_ctor`; else a published one
    /// of a proven type), the callees receive it as their `this`, built for
    /// it.
    fn inline_call_this(
        &mut self,
        targets: &[(ScriptId, std::rc::Rc<super::inline::Callee>)],
        vals: &[mir::Value],
        fallback: Option<(Opcode, Vec<mir::Value>)>,
        this_raw: Option<mir::Value>,
        this_ctor: bool,
    ) -> mir::Value {
        self.inline_call_as(targets, vals, fallback, this_raw, this_ctor, None)
    }

    /// `inline_call_this` for an op that leaves `post` on the stack, if given, and
    /// not the call's result.
    fn inline_call_as(
        &mut self,
        targets: &[(ScriptId, std::rc::Rc<super::inline::Callee>)],
        vals: &[mir::Value],
        fallback: Option<(Opcode, Vec<mir::Value>)>,
        this_raw: Option<mir::Value>,
        this_ctor: bool,
        post: Option<Slot>,
    ) -> mir::Value {
        // Facts are fixed: with every kill in the callees exiting (none
        // fenced), a kill leaves for baseline at the call's next pc, and
        // this frame's `Obj` slots keep their facts through the splice.
        // A fenced callee's continue as `ObjHint`. No `Ctor` slot does: the
        // callee can add properties to the object.
        let keep = !targets.iter().any(|(_, c)| c.fenced) && self.keepable(1);
        if keep {
            self.demote_unstable();
        } else {
            self.demote_objs();
        }
        let dirty = if keep {
            let out = post.is_none().then_some(MType::VAL_TOP);
            self.dirty_exit_as(out, post, true)
        } else {
            None
        };
        let join = self.new_block();
        let result = self.f.add_param(join, MType::VAL_TOP);
        let err = self.exit_block(true);
        let generic = self.new_block();
        let obj_b = self.new_block();
        let obj = self.f.add_param(obj_b, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![vals[0]],
            vec![
                Edge {
                    block: obj_b,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(obj_b);
        for (k, callee) in targets {
            let hit = self.new_block();
            let kt = MType::Obj(ObjInfo::kind(ObjKind::Function(Some(*k))));
            let kobj = self.f.add_param(hit, kt);
            let miss = self.new_block();
            self.term(
                Opcode::GuardScript(*k),
                vec![obj],
                vec![
                    Edge {
                        block: hit,
                        args: vec![EdgeArg::Out(0)],
                    },
                    Self::goto(miss),
                ],
            );
            self.at(hit);
            let nformals = callee.f.frame.formals as usize;
            let mut operands = vec![kobj, this_raw.unwrap_or(vals[1])];
            let undef = self.const_val(ConstVal::Undefined);
            // A callee reading its actuals gets them all.
            let argc = callee.reads_actuals.then(|| u32::try_from(vals.len() - 2).unwrap());
            let n = nformals.max(argc.map_or(0, |a| a as usize));
            for i in 0..n {
                operands.push(vals.get(2 + i).copied().unwrap_or(undef));
            }
            self.check_closures(callee, &mut operands, generic);
            let here = self.cur;
            let saved_mm = self.mm.clone();
            let saved_frames = self.f.inline_frames.len();
            self.retain_all();
            let frame_this = this_raw.map(|_| vals[1]);
            match super::inline::splice(&mut self.mm, &mut self.f, callee, 0, here, &operands, None, frame_this, argc, join, dirty.clone(), err) {
                Ok(()) => {
                    self.mm.script_addrs.insert(*k, callee.mm.script_addrs[k]);
                }
                Err(_) => {
                    // Not this one after all: the hit takes the ordinary call
                    // (the guard stays, so its script's address does too).
                    self.mm = saved_mm;
                    self.record_script(*k);
                    self.f.inline_frames.truncate(saved_frames);
                    self.term(Opcode::Jump, vec![], vec![Self::goto(generic)]);
                }
            }
            self.at(miss);
        }
        self.term(Opcode::Jump, vec![], vec![Self::goto(generic)]);
        self.at(generic);
        let e = Edge {
            block: join,
            args: vec![EdgeArg::Out(0)],
        };
        // A wrapper constructor's forward of its `this` under construction
        // to the target the analysis resolved for this copy: another target
        // (`initialize` replaced) is baseline's to call, which keeps the
        // object from every generic op (MIR-MEMORY.md §6).
        if this_ctor && CTOR_FWD_EXITS {
            let ex = self.exit_block(false);
            self.term(Opcode::Jump, vec![], vec![Self::goto(ex)]);
            self.at(join);
            return result;
        }
        let (op, args) = fallback.unwrap_or((Opcode::Call, vals.to_vec()));
        match dirty {
            Some(d) => {
                // Not `term`: the clean edge is no fence.
                self.retain_locals(&op);
                self.f.add_inst(self.cur, op, args, &[], vec![e, d, Self::goto(err)]);
                self.live = false;
            }
            None => self.term(op, args, vec![e.clone(), e, Self::goto(err)]),
        }
        self.at(join);
        result
    }

    /// `new F(args…)` of the site's one constructor inlined (§5.5): with
    /// the callee that script's function, `this` is made as a direct
    /// construct makes it (`create_this`), the body is spliced with its
    /// frame's new.target, and the result is the body's value if an
    /// object, else `this`; any other callee takes the generic construct.
    /// Operands `callee, is_constructing, args…, new.target`.
    fn inline_construct(
        &mut self,
        k: ScriptId,
        callee: &std::rc::Rc<super::inline::Callee>,
        vals: &[mir::Value],
        nslots: u32,
        word: u32,
    ) -> mir::Value {
        self.demote_objs();
        let nt = vals[vals.len() - 1];
        let join = self.new_block();
        let result = self.f.add_param(join, MType::val(TagSet::OBJECT));
        let err = self.exit_block(true);
        let generic = self.new_block();
        let obj_b = self.new_block();
        let obj = self.f.add_param(obj_b, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![vals[0]],
            vec![
                Edge {
                    block: obj_b,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(obj_b);
        let hit = self.new_block();
        let kt = MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k))));
        let kobj = self.f.add_param(hit, kt);
        self.term(
            Opcode::GuardScript(k),
            vec![obj],
            vec![
                Edge {
                    block: hit,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(generic),
            ],
        );
        self.at(hit);
        // Not a constructor (an arrow function, a method): the generic
        // construct throws.
        let is_ctor = self.inst(Opcode::FnIsCtor, vec![kobj], Some(MType::Bool));
        let ctor = self.new_block();
        self.term(Opcode::Br, vec![is_ctor], vec![Self::goto(ctor), Self::goto(generic)]);
        self.at(ctor);
        if self.is_derived(k) {
            let this = self.const_val(ConstVal::Uninitialized);
            return self.splice_construct(k, callee, vals, nt, kobj, None, this, join, result, err, generic, nslots, word);
        }
        // A layout constructor that is its own new.target (`new F()`):
        // `this` from its `prototype`, read by name (its fail exits before
        // the `new`), an allocation (MIR-MEMORY.md §6). Else a fence: the
        // next pc's value is the construct's, not `this`, so a kill here
        // has nowhere to exit to.
        let proto_atom = self.mm.intern_atom(&"prototype".encode_utf16().collect::<Vec<u16>>());
        let new_this = NEW_THIS && nt == vals[0] && self.ctor_of_word(k, word).is_some() && self.data_get_ok(proto_atom);
        let mut callee = callee.clone();
        // The constructor's leading stores of its formals, made with the
        // allocation (`new_this.init`): the body is built for the object
        // with those fields, and skips them.
        let prefilled = if new_this && PREFILL_INITS {
            self.ctor_prefill(k, word, &vals[2..vals.len() - 1])
        } else {
            None
        };
        if let Some((key, t, xs, c)) = prefilled {
            self.inline_sites = (self.inline_sites + c.sites).saturating_sub(callee.sites);
            callee = c;
            let proto = self.data_get(proto_atom, vals[0]);
            let n = u32::try_from(xs.len()).unwrap();
            let ok = self.new_block();
            let this_n = self.f.add_param(ok, Ty::Ctor(key, FieldSet::prefix(n), t).mir());
            let (fail, err) = (self.exit_block(false), self.exit_block(true));
            let op = Opcode::NewThisInit {
                nslots,
                word,
                key: crate::ids::LayoutKey::new(key),
                types: t,
                n,
            };
            let mut operands = vec![kobj, proto];
            operands.extend(xs);
            self.term(
                op,
                operands,
                vec![
                    Edge {
                        block: ok,
                        args: vec![EdgeArg::Out(0)],
                    },
                    Self::goto(fail),
                    Self::goto(err),
                ],
            );
            self.at(ok);
            let this = self.inst(Opcode::Box, vec![this_n], Some(mir::ops::box_type(&self.f.ty(this_n)).expect("objects box")));
            let this = self.weaken(this, MType::val(TagSet::OBJECT));
            return self.splice_construct(k, &callee, vals, nt, kobj, Some(this), this_n, join, result, err, generic, nslots, word);
        }
        let this = if new_this {
            let proto = self.data_get(proto_atom, vals[0]);
            let ok = self.new_block();
            let o = self.f.add_param(ok, MType::val(TagSet::OBJECT));
            let (fail, err) = (self.exit_block(false), self.exit_block(true));
            let made = Edge {
                block: ok,
                args: vec![EdgeArg::Out(0)],
            };
            self.term(Opcode::NewThis(nslots, word), vec![kobj, proto], vec![made, Self::goto(fail), Self::goto(err)]);
            self.at(ok);
            o
        } else {
            self.js_fence(Opcode::CreateThis(nslots, word), vec![vals[0], nt], MType::val(TagSet::OBJECT))
        };
        // The object `create_this` made carries `word` (§2.3): under
        // construction for the constructor's own layout, with no field
        // yet. The body is built for that `this`, whose adds are then
        // `init_field`s and whose methods see its construction state.
        let mut this_op = this;
        if let Some((key, t)) = self.ctor_of_word(k, word) {
            if let Some(c) = self.s.callee_ctx(k, &[], Some((key, FieldSet::EMPTY, t)), None, self.admitted) {
                self.inline_sites = (self.inline_sites + c.sites).saturating_sub(callee.sites);
                let o = self.assert_guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![this], MType::OBJ_TOP);
                let g = Opcode::GuardCtor {
                    key: crate::ids::LayoutKey::new(key),
                    n: FieldSet::EMPTY,
                    types: t,
                };
                this_op = self.assert_guard(g, vec![o], Ty::Ctor(key, FieldSet::EMPTY, t).mir());
                callee = c;
            }
        }
        self.splice_construct(k, &callee, vals, nt, kobj, Some(this), this_op, join, result, err, generic, nslots, word)
    }

    /// Whether `k` is the constructor of a derived class.
    fn is_derived(&self, k: ScriptId) -> bool {
        matches!(self.s.ctx.source.object(crate::source::SourceObjectId::new(k.get())),
            crate::source::SourceObject::Script(ks) if ks.is_derived_class_ctor())
    }

    /// What a `super` call in this script allocates: from the inlined `new`, or
    /// for a `new` of this script.
    fn super_new_target(&self) -> Option<SuperAlloc> {
        self.s.ictx.new_target.or_else(|| {
            (self.s.derived && self.s.inline_depth == 0).then(|| {
                let (script, site) = (self.s.sid, self.site(self.pc));
                SuperAlloc {
                    script,
                    nslots: crate::wasm::mir::stamp::construct_nslots(self.s.ctx, Some(script), site),
                    word: self.s.alloc_word(Some(script), site),
                }
            })
        })
    }

    /// `super(args…)`: the construct of the parent on `[callee, IS_CONSTRUCTING,
    /// args…, new.target]`, which makes `this`.
    fn super_call(&mut self, argc: usize) {
        self.publish_this();
        let n = self.st.len();
        let operands: Vec<Slot> = self.st.drain(n - argc - 3..).collect();
        let vals: Vec<mir::Value> = operands.into_iter().map(|x| self.boxed(x)).collect();
        let target = self.s.ctx.facts.apply_targets.get(&self.site(self.pc)).copied().filter(|_| INLINE_CONSTRUCT);
        let t = self.super_new_target();
        let inlined = target.zip(t).and_then(|(k, t)| self.inline_super(k, t, &vals));
        let r = inlined.unwrap_or_else(|| self.construct_super(t, vals));
        self.push(r, Ty::Val(TagSet::OBJECT));
    }

    /// Returns what a `super` call in this script allocates for each known subclass.
    /// Only a constructor compiled by itself can have another `new.target`.
    fn subclass_allocs(&mut self) -> Vec<SuperAlloc> {
        /// Each class adds a guard and a call.
        const MAX_SUBCLASSES: usize = 4;
        if self.s.ictx.new_target.is_some() || !self.s.derived || self.s.inline_depth != 0 {
            return vec![];
        }
        let ctx = self.s.ctx;
        let Some(ks) = ctx.facts.subclass_ctors.get(&self.s.sid) else {
            return vec![];
        };
        let site = self.site(self.pc);
        let mut out = vec![];
        for &script in ks.iter().take(MAX_SUBCLASSES) {
            let nslots = crate::wasm::mir::stamp::construct_nslots(ctx, Some(script), site);
            let word = self.s.alloc_word(Some(script), site);
            if self.ctor_of_word(script, word).is_some() {
                out.push(SuperAlloc { script, nslots, word });
            }
        }
        out
    }

    /// The generic constructs of a `super` call for each class of `allocs`, to
    /// `join`. Continues in a new block if `new.target` is none of them.
    fn construct_each(&mut self, allocs: &[SuperAlloc], vals: &[mir::Value], join: mir::Block) {
        for t in allocs {
            let miss = self.new_block();
            self.guard_fn_or(vals[vals.len() - 1], t.script, miss);
            let v = self.js(Opcode::Construct(t.nslots, t.word), vals.to_vec(), MType::val(TagSet::OBJECT));
            let e = Edge {
                block: join,
                args: vec![EdgeArg::Value(v)],
            };
            self.term(Opcode::Jump, vec![], vec![e]);
            self.at(miss);
        }
    }

    /// The generic construct of a `super` call. If `new.target` is the class `t` or
    /// a known subclass, the object is allocated for it.
    fn construct_super(&mut self, t: Option<SuperAlloc>, vals: Vec<mir::Value>) -> mir::Value {
        let ty = MType::val(TagSet::OBJECT);
        let other = Opcode::Construct(crate::wasm::mir::abi::NO_NSLOTS, 0);
        let t = t.filter(|t| self.ctor_of_word(t.script, t.word).is_some());
        if let Some(t) = t.filter(|_| self.s.ictx.new_target.is_some()) {
            return self.js(Opcode::Construct(t.nslots, t.word), vals, ty);
        }
        let allocs: Vec<SuperAlloc> = t.into_iter().chain(self.subclass_allocs()).collect();
        if allocs.is_empty() {
            return self.js(other, vals, ty);
        }
        self.demote_for_generic_arm(1);
        let join = self.new_block();
        let r = self.f.add_param(join, ty);
        self.construct_each(&allocs, &vals, join);
        let v = self.js(other, vals, ty);
        let e = Edge {
            block: join,
            args: vec![EdgeArg::Value(v)],
        };
        self.term(Opcode::Jump, vec![], vec![e]);
        self.at(join);
        r
    }

    /// `super(args…)` with the parent constructor `k` inlined, operands `callee,
    /// is_constructing, args…, new.target`. If the parent isn't derived itself,
    /// the object is made here with the prototype of `new.target`, for the layout
    /// of the class `t` that is constructed, and the parent's body adds its fields.
    /// Another parent or `new.target` takes a generic construct.
    fn inline_super(&mut self, k: ScriptId, t: SuperAlloc, vals: &[mir::Value]) -> Option<mir::Value> {
        let derived = self.is_derived(k);
        let layout = self.ctor_of_word(t.script, t.word);
        let proto_atom = self.mm.intern_atom(&"prototype".encode_utf16().collect::<Vec<u16>>());
        if !derived && (layout.is_none() || !self.data_get_ok(proto_atom)) {
            return None;
        }
        self.new_target = Some(t);
        self.argc = u32::try_from(vals.len() - 3).ok();
        let this_ctor = layout.filter(|_| !derived).map(|(key, types)| (key, FieldSet::EMPTY, types));
        let (_, callee) = self
            .admit(&[k], true, false, &|s, k, ictx| s.callee_ctx(k, &[], this_ctor, None, ictx))?
            .remove(0);
        self.demote_objs();
        let nt = vals[vals.len() - 1];
        let join = self.new_block();
        let result = self.f.add_param(join, MType::val(TagSet::OBJECT));
        let err = self.exit_block(true);
        let generic = self.new_block();
        let kobj = self.guard_fn_or(vals[0], k, generic);
        let is_ctor = self.inst(Opcode::FnIsCtor, vec![kobj], Some(MType::Bool));
        let ctor = self.new_block();
        self.term(Opcode::Br, vec![is_ctor], vec![Self::goto(ctor), Self::goto(generic)]);
        self.at(ctor);
        let subclasses = self.subclass_allocs();
        let others = if subclasses.is_empty() { generic } else { self.new_block() };
        let nt_obj = self.guard_fn_or(nt, t.script, others);
        if others != generic {
            let here = (self.cur, self.live);
            self.at(others);
            self.construct_each(&subclasses, vals, join);
            self.term(Opcode::Jump, vec![], vec![Self::goto(generic)]);
            (self.cur, self.live) = here;
        }
        let (this, this_op) = match this_ctor {
            None => (None, self.const_val(ConstVal::Uninitialized)),
            Some((key, n, types)) => {
                let proto = self.data_get(proto_atom, nt);
                let ok = self.new_block();
                let this = self.f.add_param(ok, MType::val(TagSet::OBJECT));
                let (fail, err) = (self.exit_block(false), self.exit_block(true));
                let made = Edge {
                    block: ok,
                    args: vec![EdgeArg::Out(0)],
                };
                self.term(
                    Opcode::NewThis(t.nslots, t.word),
                    vec![nt_obj, proto],
                    vec![made, Self::goto(fail), Self::goto(err)],
                );
                self.at(ok);
                let o = self.assert_guard(Opcode::GuardUnbox(UnboxKind::Obj), vec![this], MType::OBJ_TOP);
                let g = Opcode::GuardCtor {
                    key: crate::ids::LayoutKey::new(key),
                    n,
                    types,
                };
                (Some(this), self.assert_guard(g, vec![o], Ty::Ctor(key, n, types).mir()))
            }
        };
        // The generic construct allocates the same object if `new.target` is known.
        let (nslots, word) = if self.s.ictx.new_target.is_some() {
            (t.nslots, t.word)
        } else {
            (crate::wasm::mir::abi::NO_NSLOTS, 0)
        };
        let r = self.splice_construct(k, &callee, vals, nt, kobj, this, this_op, join, result, err, generic, nslots, word);
        if let Some(out) = callee.this_out {
            self.ctor_hint.insert(r, out);
        }
        Some(r)
    }

    /// Record what the lowering needs to know of script `k` for a `guard.script`.
    fn record_script(&mut self, k: ScriptId) {
        if let crate::source::SourceObject::Script(ks) =
            self.s.ctx.source.object(crate::source::SourceObjectId::new(k.get()))
        {
            self.mm.script_addrs.insert(k, ks.addr);
            if ks.is_class_ctor {
                self.mm.class_ctors.insert(k);
            }
        }
    }

    /// Returns boxed `v` as a function of script `k`. Other values go to `miss`.
    fn guard_fn_or(&mut self, v: mir::Value, k: ScriptId, miss: mir::Block) -> mir::Value {
        self.record_script(k);
        let (obj_b, hit) = (self.new_block(), self.new_block());
        let obj = self.f.add_param(obj_b, MType::OBJ_TOP);
        let kobj = self.f.add_param(hit, MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k)))));
        let out = |block| Edge {
            block,
            args: vec![EdgeArg::Out(0)],
        };
        self.term(Opcode::GuardUnbox(UnboxKind::Obj), vec![v], vec![out(obj_b), Self::goto(miss)]);
        self.at(obj_b);
        self.term(Opcode::GuardScript(k), vec![obj], vec![out(hit), Self::goto(miss)]);
        self.at(hit);
        kobj
    }

    /// For an inlined `new` of constructor `k` (allocation word `word`)
    /// with arguments `args`: its leading formal stores
    /// (`ctor_formal_prefix`) that are its layout's first fields, in order,
    /// as the layout key, TYPES, the values (of the fields' claims: guarded
    /// here, exiting before the `new`) and the body built for the object
    /// holding them. `None` where there are none.
    #[allow(clippy::type_complexity)]
    fn ctor_prefill(
        &mut self,
        k: ScriptId,
        word: u32,
        args: &[mir::Value],
    ) -> Option<(u32, bool, Vec<mir::Value>, std::rc::Rc<super::inline::Callee>)> {
        let (key, t) = self.ctor_of_word(k, word)?;
        let ctx = self.s.ctx;
        let crate::source::SourceObject::Script(ks) = ctx.source.object(crate::source::SourceObjectId::new(k.get())) else {
            return None;
        };
        let fields = self.ctor_layout(key)?;
        let mut formals: Vec<usize> = vec![];
        for (gc, j, _) in ctor_formal_prefix(ks) {
            let i = formals.len();
            if i >= fields.len() || usize::from(j) >= args.len() {
                break;
            }
            let named = ks.gcthings.get(gc as usize).is_some_and(|&g| {
                !g.is_other()
                    && matches!(ctx.source.object(g), crate::source::SourceObject::String(s) if s.chars() == self.mm.atoms[fields[i].0].chars())
            });
            if !named {
                break;
            }
            formals.push(usize::from(j));
        }
        if formals.is_empty() {
            return None;
        }
        let n = u32::try_from(formals.len()).unwrap();
        let c = self.s.callee_ctx(k, &[], Some((key, FieldSet::prefix(n), t)), None, self.admitted)?;
        let xs = formals
            .iter()
            .enumerate()
            .map(|(i, &j)| {
                let (x, claim) = (args[j], fields[i].1);
                let ctags = match claim {
                    MType::Val(s) => s.tags,
                    _ => TagSet::ALL,
                };
                let xtags = match self.f.ty(x) {
                    MType::Val(s) => s.tags,
                    _ => TagSet::ALL,
                };
                if xtags.is_nonempty_subset_of(ctags) {
                    self.weaken(x, claim)
                } else {
                    self.guard(Opcode::GuardTags(ctags), vec![x], claim)
                }
            })
            .collect();
        Some((key, t, xs, c))
    }

    /// `inline_construct`'s splice of the constructor `callee` (`k`) for
    /// `this_op` (`this` boxed), and its result rule: the body's value if
    /// an object, else `this`, at `join` (`result`); the generic construct
    /// where the splice fails. Returns `result`.
    #[allow(clippy::too_many_arguments)]
    fn splice_construct(
        &mut self,
        k: ScriptId,
        callee: &std::rc::Rc<super::inline::Callee>,
        vals: &[mir::Value],
        nt: mir::Value,
        kobj: mir::Value,
        this: Option<mir::Value>,
        this_op: mir::Value,
        join: mir::Block,
        result: mir::Value,
        err: mir::Block,
        generic: mir::Block,
        nslots: u32,
        word: u32,
    ) -> mir::Value {
        let nformals = callee.f.frame.formals as usize;
        let nargs = vals.len() - 3;
        let mut operands = vec![kobj, this_op];
        let undef = self.const_val(ConstVal::Undefined);
        // A constructor reading its actuals gets them all.
        let argc = callee.reads_actuals.then(|| u32::try_from(nargs).unwrap());
        for i in 0..nformals.max(argc.map_or(0, |a| a as usize)) {
            operands.push(if i < nargs { vals[2 + i] } else { undef });
        }
        // The body's value, then the construct's result rule.
        let ret = self.new_block();
        let r = self.f.add_param(ret, MType::VAL_TOP);
        let saved_mm = self.mm.clone();
        let saved_frames = self.f.inline_frames.len();
        let here = self.cur;
        self.retain_all();
        match super::inline::splice(&mut self.mm, &mut self.f, callee, 0, here, &operands, Some(nt), None, argc, ret, None, err) {
            Ok(()) => {
                self.mm.script_addrs.insert(k, callee.mm.script_addrs[&k]);
                self.live = false;
                self.at(ret);
                let t = self.new_block();
                self.term(
                    Opcode::GuardTags(TagSet::OBJECT),
                    vec![r],
                    vec![
                        Edge {
                            block: join,
                            args: vec![EdgeArg::Out(0)],
                        },
                        Self::goto(t),
                    ],
                );
                self.at(t);
                match this {
                    Some(this) => self.term(
                        Opcode::Jump,
                        vec![],
                        vec![Edge {
                            block: join,
                            args: vec![EdgeArg::Value(this)],
                        }],
                    ),
                    // A derived constructor only returns objects.
                    None => self.term(Opcode::Unreachable, vec![], vec![]),
                }
            }
            Err(_) => {
                self.mm = saved_mm;
                self.mm.script_addrs.insert(k, callee.mm.script_addrs[&k]);
                self.mm.class_ctors.extend(&callee.mm.class_ctors);
                self.f.inline_frames.truncate(saved_frames);
                self.term(Opcode::Jump, vec![], vec![Self::goto(generic)]);
            }
        }
        self.at(generic);
        let e = Edge {
            block: join,
            args: vec![EdgeArg::Out(0)],
        };
        self.term(Opcode::Construct(nslots, word), vals.to_vec(), vec![e.clone(), e, Self::goto(err)]);
        self.at(join);
        result
    }

    /// `target.apply(this, arguments)` at a proven forward site
    /// (`compute_apply_fwd_pcs`: the arguments object feeds only such calls,
    /// so it was never made), operands `apply, target, this, placeholder`.
    /// With the `.apply` the pristine builtin, the site's known targets
    /// are inlined, their formals read from this frame's actuals; any other
    /// target, or another `.apply`, forwards through the runtime.
    fn apply_forward(&mut self, vals: &[mir::Value], this_ctor: Option<((u32, FieldSet, bool), Slot)>) -> mir::Value {
        let site = self.site(self.pc);
        let facts = &self.s.ctx.facts;
        // Resolved for the site that entered this copy where the analysis
        // has it per entry.
        let per_entry = self.s.ictx.entry.and_then(|e| facts.apply_targets_in.get(&(e, site)));
        let sids: Vec<ScriptId> = match per_entry.or_else(|| facts.apply_targets.get(&site)) {
            Some(&k) => vec![k],
            None => facts.apply_target_sets.get(&site).cloned().unwrap_or_default(),
        };
        let helper = (Opcode::ApplyFwd, vec![vals[0], vals[1], vals[2]]);
        // A target reading its actuals would need this frame's count. A
        // `this` under construction (a wrapper constructor's forward to its
        // `initialize`): targets built for it, as `call_forward`'s.
        let tc = this_ctor.map(|(c, _)| c);
        let build = |s: &Shape<'a>, k, ictx| s.callee_ctx(k, &[], tc, None, ictx).filter(|c| !c.reads_actuals);
        let Some(targets) = self.admit(&sids, false, false, &build) else {
            return self.js(helper.0, helper.1, MType::VAL_TOP);
        };
        let raw = this_ctor.map(|(_, x)| self.ctor_pass(x, vals[2]));
        // Arms with fences meet at `join`: `Obj` slots go in as `ObjHint`.
        // Without one (both arms keep), they keep their facts.
        if targets.iter().any(|(_, c)| c.fenced) {
            self.demote_objs();
        }
        self.demote_for_generic_arm(1);
        let join = self.new_block();
        let result = self.f.add_param(join, MType::VAL_TOP);
        let (fast, slow) = (self.new_block(), self.new_block());
        let is_apply = self.inst(
            Opcode::JsIsBuiltin(crate::wasm::translate::BC_FUN_APPLY),
            vec![vals[0]],
            Some(MType::Bool),
        );
        self.term(Opcode::Br, vec![is_apply], vec![Self::goto(fast), Self::goto(slow)]);
        self.at(fast);
        let n = targets.iter().map(|(_, c)| c.f.frame.formals).max().unwrap_or(0);
        let mut call = vec![vals[1], vals[2]];
        for k in 0..n {
            call.push(self.inst(Opcode::ActualArgOr(k), vec![], Some(MType::VAL_TOP)));
        }
        let r = self.inline_call_this(&targets, &call, Some(helper.clone()), raw, raw.is_some());
        if raw.is_some() {
            self.ctor_after(&targets, vals[2]);
        }
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(r)],
            }],
        );
        self.at(slow);
        if raw.is_some() && CTOR_FWD_EXITS {
            // Another `.apply` for a `this` under construction: baseline's
            // (`inline_call_this`'s rule).
            let ex = self.exit_block(false);
            self.term(Opcode::Jump, vec![], vec![Self::goto(ex)]);
        } else {
            let r = self.js(helper.0, helper.1, MType::VAL_TOP);
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: join,
                    args: vec![EdgeArg::Value(r)],
                }],
            );
        }
        self.at(join);
        result
    }

    /// `hasOwnProperty.call(o, k)` where the analysis resolved the site's
    /// target to the builtin (`apply_natives`).
    fn hasown_site(&self) -> bool {
        let site = self.site(self.pc);
        let facts = &self.s.ctx.facts;
        facts.apply_sites.get(&site) == Some(&crate::facts::CallForm::Call)
            && facts.apply_natives.get(&site) == Some(&crate::facts::ApplyNative::HasOwnProperty)
    }

    /// The native forward, operands `call, target, o, k`: with the `.call`
    /// and the target the pristine builtins, the `HasOwn` op on `k, o`;
    /// otherwise the generic call.
    fn hasown_call(&mut self, vals: &[mir::Value]) -> mir::Value {
        use crate::wasm::translate::{BC_FUN_CALL, BC_OBJ_HASOWN};
        self.demote_for_generic_arm(1);
        let join = self.new_block();
        let result = self.f.add_param(join, MType::VAL_TOP);
        let (check, fast, slow) = (self.new_block(), self.new_block(), self.new_block());
        let is_call = self.inst(Opcode::JsIsBuiltin(BC_FUN_CALL), vec![vals[0]], Some(MType::Bool));
        self.term(Opcode::Br, vec![is_call], vec![Self::goto(check), Self::goto(slow)]);
        self.at(check);
        let is_hasown = self.inst(Opcode::JsIsBuiltin(BC_OBJ_HASOWN), vec![vals[1]], Some(MType::Bool));
        self.term(Opcode::Br, vec![is_hasown], vec![Self::goto(fast), Self::goto(slow)]);
        for (b, r) in [(fast, true), (slow, false)] {
            self.at(b);
            let r = if r {
                self.js(Opcode::JsRt(RtOp::HasOwn), vec![vals[3], vals[2]], MType::val(TagSet::BOOLEAN))
            } else {
                self.js(Opcode::Call, vals.to_vec(), MType::VAL_TOP)
            };
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: join,
                    args: vec![EdgeArg::Value(r)],
                }],
            );
        }
        self.at(join);
        result
    }

    /// `target.call(thisArg, args…)` at a site whose target the analysis
    /// resolved (`apply_targets`, `apply_target_sets`), operands `call,
    /// target, thisArg, args…`: with the `.call` the pristine builtin, the
    /// targets are inlined with `thisArg` as their `this` (a delegating
    /// constructor's `Super.call(this, …)`), built knowing the closures
    /// `fns` the call passes; any other target, or another `.call`, calls
    /// generically. `None` where nothing can be inlined.
    fn call_forward(
        &mut self,
        vals: &[mir::Value],
        fns: &[Option<ScriptId>],
        this_ctor: Option<((u32, FieldSet, bool), Slot, mir::Value)>,
    ) -> Option<mir::Value> {
        if !CALL_FWD {
            return None;
        }
        let site = self.site(self.pc);
        let facts = &self.s.ctx.facts;
        if facts.apply_sites.get(&site) != Some(&crate::facts::CallForm::Call) {
            return None;
        }
        let sids: Vec<ScriptId> = match facts.apply_targets.get(&site) {
            Some(&k) => vec![k],
            None => facts.apply_target_sets.get(&site).cloned().unwrap_or_default(),
        };
        let tc = this_ctor.map(|(c, ..)| c);
        let targets = self.admit(&sids, false, false, &|s, k, ictx| s.callee_ctx(k, fns, tc, None, ictx))?;
        let raw = this_ctor.map(|(_, x, boxed)| self.ctor_pass(x, boxed));
        let generic = (Opcode::Call, vals.to_vec());
        // Arms with fences meet at `join`: `Obj` slots go in as `ObjHint`.
        if targets.iter().any(|(_, c)| c.fenced) {
            self.demote_objs();
        }
        self.demote_for_generic_arm(1);
        let join = self.new_block();
        let result = self.f.add_param(join, MType::VAL_TOP);
        let (fast, slow) = (self.new_block(), self.new_block());
        let is_call = self.inst(
            Opcode::JsIsBuiltin(crate::wasm::translate::BC_FUN_CALL),
            vec![vals[0]],
            Some(MType::Bool),
        );
        self.term(Opcode::Br, vec![is_call], vec![Self::goto(fast), Self::goto(slow)]);
        self.at(fast);
        let r = self.inline_call_this(&targets, &vals[1..], Some(generic.clone()), raw, raw.is_some());
        if raw.is_some() {
            self.ctor_after(&targets, vals[2]);
        }
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(r)],
            }],
        );
        self.at(slow);
        let r = self.js(generic.0, generic.1, MType::VAL_TOP);
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: join,
                args: vec![EdgeArg::Value(r)],
            }],
        );
        self.at(join);
        Some(result)
    }

    /// A generic op: both success edges continue with its output (of type
    /// `out`); an exception goes to the op's throw block.
    fn js(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        if let Some(r) = self.js_keep(op, args.clone(), Some(out), None) {
            return r.unwrap();
        }
        self.js_fence(op, args, out)
    }

    /// A generic op whose both success edges continue (a fence).
    fn js_fence(&mut self, op: Opcode, args: Vec<mir::Value>, out: MType) -> mir::Value {
        let ok = self.new_block();
        let p = self.f.add_param(ok, out);
        let err = self.exit_block(true);
        let e = Edge {
            block: ok,
            args: vec![EdgeArg::Out(0)],
        };
        self.term(op, args, vec![e.clone(), e, Self::goto(err)]);
        self.at(ok);
        p
    }

    // --- control flow ----------------------------------------------------------

    /// The MIR block for leader `pc`, entered from `from` (a pc, or `None`
    /// for the entry root): a loop's preheader when the edge comes from
    /// outside the loop.
    fn block_for(&mut self, pc: Pc, from: Option<Pc>) -> Option<mir::Block> {
        let tys = self.entry_types.get(&pc)?.clone();
        let make = |r: &mut Self| {
            let b = r.new_block();
            for t in tys.iter().filter(|&&t| t != Ty::Dead) {
                r.f.add_param(b, t.mir());
            }
            b
        };
        let h = match self.blocks.get(&pc) {
            Some(&b) => b,
            None => {
                let b = make(self);
                self.blocks.insert(pc, b);
                b
            }
        };
        let Some(&end) = self.s.loops.get(&pc) else {
            return Some(h);
        };
        if from.is_some_and(|f| f >= pc && f < end) {
            return Some(h);
        }
        if let Some(&p) = self.preheaders.get(&pc) {
            return Some(p);
        }
        let p = make(self);
        self.preheaders.insert(pc, p);
        let depth = u32::try_from(tys.len() - self.frame_len()).unwrap();
        self.f.frame.depths.entry(pc).or_insert(depth);
        self.f.loops.push(LoopDecl {
            header: h,
            preheader: p,
            entry: Some(mir::func::LoopEntry {
                pc,
                slots: tys.iter().map(|&t| t != Ty::Dead).collect(),
                state: vec![],
            }),
        });
        let saved = (self.cur, self.live);
        self.at(p);
        let args = self.f.blocks[p]
            .params
            .iter()
            .map(|&v| EdgeArg::Value(v))
            .collect();
        self.term(Opcode::Jump, vec![], vec![Edge { block: h, args }]);
        (self.cur, self.live) = saved;
        Some(p)
    }

    /// The edge from the current point (the op at `from`) to leader `to`.
    /// - `to` not entered yet (a forward edge): a trampoline that `to`'s
    ///   entry fills in.
    /// - `to` entered (a loop's back edge): convert the frame to its entry
    ///   types. `None` when they are narrower than the frame's: the run is
    ///   then not the last (`widen`), and the edge is left out.
    fn edge_to(&mut self, to: Pc, from: Option<Pc>) -> Option<Edge> {
        // A formal a mapped `arguments` aliases is written through the
        // frame (`ArgsMappedSet`), which leaves its slot dead on this path;
        // where the target takes a value for it, the current one, read
        // back (else the target's entry types never settle). A target not
        // entered yet takes one for each slot live there, and the read-back
        // has to come before its entry types are joined from its edges'.
        if self.mapped() {
            for n in 0..self.s.nargs {
                let ix = self.arg_ix(n);
                let wanted = match self.entry_types.get(&to) {
                    Some(want) => want.get(ix).is_some_and(|&t| t != Ty::Dead),
                    None => self.s.live.get(&to).is_some_and(|l| l[ix]),
                };
                if wanted && self.st[ix].ty == Ty::Dead {
                    let v = self.inst(Opcode::ArgsMapped(n), vec![], Some(MType::VAL_TOP));
                    self.st[ix] = Slot {
                        v,
                        ty: Ty::Val(TagSet::ALL),
                    };
                }
            }
        }
        // The values of a root come from the frame, so which symbol a private
        // name has is not known there.
        if self.s.loops.contains_key(&to) {
            self.widen_private_keys();
        }
        let tys: Vec<Ty> = self.st.iter().map(|x| x.ty).collect();
        match self.out.get_mut(&to) {
            Some(o) => {
                for (a, b) in o.iter_mut().zip(&tys) {
                    *a = a.join(*b);
                }
            }
            None => {
                self.out.insert(to, tys.clone());
            }
        }
        let Some(want) = self.entry_types.get(&to).cloned() else {
            let t = self.new_block();
            let args = self
                .st
                .clone()
                .iter()
                .filter(|x| x.ty != Ty::Dead)
                .map(|x| {
                    self.f.add_param(t, x.ty.mir());
                    EdgeArg::Value(x.v)
                })
                .collect();
            self.pending.entry(to).or_default().push((t, tys, from));
            let ctors = self.st.iter().map(|&x| self.ctor_state(x)).collect();
            self.pending_ctors.entry(to).or_default().push(ctors);
            return Some(Edge { block: t, args });
        };
        if want.len() != tys.len() || !tys.iter().zip(&want).all(|(a, b)| a.fits(*b)) {
            self.widen = true;
            for (i, (a, &b)) in tys.iter().zip(&want).enumerate() {
                if !a.fits(b) && self.hoist.get(&(to, i)) == Some(&b) {
                    self.hoist_miss.insert((to, i));
                }
            }
            return None;
        }
        if HOIST_NATIVE && self.s.loops.contains_key(&to) {
            for (i, (&a, &b)) in tys.iter().zip(&want).enumerate() {
                if matches!(a, Ty::Native | Ty::Ta(_)) && matches!(b, Ty::Val(t) if TagSet::OBJECT.subset_of(t)) {
                    self.hoist_req.insert((to, i), a);
                }
            }
        }
        let block = self.block_for(to, from)?;
        let st = self.st.clone();
        let args = st
            .iter()
            .zip(&want)
            .enumerate()
            .filter(|(_, (_, &t))| t != Ty::Dead)
            .map(|(_, (&x, &t))| EdgeArg::Value(self.convert(x, t)))
            .collect();
        Some(Edge { block, args })
    }

    fn widen_private_keys(&mut self) {
        for x in &mut self.st {
            if matches!(x.ty, Ty::PrivateKey(_)) {
                x.ty = Ty::Val(x.ty.tags());
            }
        }
    }

    fn jump_to(&mut self, to: Pc, from: Option<Pc>) {
        match self.edge_to(to, from) {
            Some(e) => self.term(Opcode::Jump, vec![], vec![e]),
            None => self.term(Opcode::Unreachable, vec![], vec![]),
        }
    }

    /// Narrowing from a dynamic test (§8): a test of whether `x`'s tag
    /// is in `tags` (negated if `negate`) that the next op branches on,
    /// fused with that branch into one `guard.tags` whose ok edge carries
    /// `x` narrowed to the branch it takes, every slot holding it
    /// replaced there, and whose fail edge is the other branch. False
    /// (nothing emitted) unless the next op is a `JumpIfTrue` or
    /// `JumpIfFalse` that no other edge reaches and `x` is a boxed value
    /// the test can narrow.
    fn fuse_test(&mut self, x: Slot, tags: TagSet, negate: bool) -> bool {
        let Ty::Val(have) = x.ty else { return false };
        let narrowed = have.intersect(tags);
        if !NARROW_TESTS || narrowed.is_empty() || narrowed == have {
            return false;
        }
        let Some(bpc) = self.next_pc else { return false };
        if self.s.leaders.contains(&bpc) {
            return false;
        }
        let Some(bop) = self.s.op_at(bpc) else { return false };
        if !matches!(bop, JSOp::JumpIfTrue | JSOp::JumpIfFalse) {
            return false;
        }
        let off = self.s.imms(bpc).next_int32().unwrap();
        let (taken, fall) = (bpc.branch(off), bpc + bop.len());
        // Where control goes when the tag is in `tags`, and when not.
        let cond_true = if bop == JSOp::JumpIfTrue { taken } else { fall };
        let cond_false = if bop == JSOp::JumpIfTrue { fall } else { taken };
        let (inside, outside) = if negate { (cond_false, cond_true) } else { (cond_true, cond_false) };
        // Narrow the side that learns something: a value that is not null
        // or undefined, rather than one that is.
        let nullish = TagSet::prims(PRIM_NULL | PRIM_UNDEFINED);
        let (tags, narrowed, inside, outside) = if tags.subset_of(nullish) {
            let rest = have.minus(tags);
            (rest, rest, outside, inside)
        } else {
            (tags, narrowed, inside, outside)
        };
        let v = self.boxed(x);
        let (nb, fb) = (self.new_block(), self.new_block());
        let nv = self.f.add_param(nb, MType::val(narrowed));
        self.term(
            Opcode::GuardTags(tags),
            vec![v],
            vec![
                Edge {
                    block: nb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fb),
            ],
        );
        self.at(nb);
        let saved = self.st.clone();
        for y in self.st.iter_mut().filter(|y| y.v == x.v) {
            *y = Slot {
                v: nv,
                ty: Ty::Val(narrowed),
            };
        }
        self.jump_to(inside, Some(bpc));
        self.st = saved;
        self.at(fb);
        self.jump_to(outside, Some(bpc));
        true
    }

    /// Push whether `typeof a` is the type in `operand`, as `JSOp::TypeofEq`
    /// encodes it, or branch on it.
    fn typeof_eq(&mut self, a: Slot, operand: u8) {
        let negate = operand & 0x80 != 0;
        if let Some(is) = typeof_by_tags(a.ty.tags(), operand & 0x0f) {
            let r = self.inst(Opcode::ConstBool(is != negate), vec![], Some(MType::Bool));
            self.push(r, Ty::Bool);
            return;
        }
        // A type whose values are exactly some tags (no object is
        // one): a tag test.
        let exact = match operand & 0x0f {
            3 => Some(TagSet::STRING),
            4 => Some(TagSet::NUMBER),
            5 => Some(TagSet::BOOLEAN),
            6 => Some(TagSet::prims(crate::opsem::PRIM_SYMBOL)),
            7 => Some(TagSet::prims(PRIM_BIGINT)),
            _ => None,
        };
        if exact.is_some_and(|t| self.fuse_test(a, t, negate)) {
            return;
        }
        let x = self.boxed(a);
        let r = self.inst(Opcode::JsTypeofEq(operand), vec![x], Some(MType::Bool));
        self.push(r, Ty::Bool);
    }

    /// If `t` is `typeof x` and `name` the constant name of a type, `x` and that
    /// type's `JSType`. The bytecode emitter only fuses such a comparison if `x`
    /// is a variable.
    fn typeof_test(&self, t: Slot, name: Slot) -> Option<(Slot, u8)> {
        const TYPES: [&str; 8] = ["undefined", "object", "function", "string", "number", "boolean", "symbol", "bigint"];
        let mir::func::ValueDef::Result(i, 0) = self.f.values[t.v].def else { return None };
        if self.f.insts[i].op != Opcode::JsTypeof {
            return None;
        }
        let name = self.mm.atoms[self.const_key_atom(name)?].chars();
        let ty = (0u8..).zip(TYPES).find(|(_, n)| name.iter().copied().eq(n.encode_utf16()))?.0;
        let v = self.f.insts[i].args[0];
        let MType::Val(claim) = self.f.ty(v) else { return None };
        Some((Slot { v, ty: Ty::Val(claim.tags) }, ty))
    }

    /// Narrowing from `x instanceof C` (§8), whose boolean is on top of
    /// the stack, where the next op branches on it: the true side knows
    /// `x` is an object (an ordinary function's `instanceof` walks a
    /// prototype chain, which a primitive has none of), so there `x` is
    /// `guard.tags object`ed and replaced in every slot. A primitive can
    /// answer true only through a custom `Symbol.hasInstance`; that exits
    /// at the branch with the result on the stack (the op has happened).
    /// Nothing is emitted unless the next op is a `JumpIfTrue` or
    /// `JumpIfFalse` that no other edge reaches and `x` is a boxed value
    /// that may be an object and may be something else.
    fn narrow_instanceof(&mut self, x: Slot) {
        let Ty::Val(have) = x.ty else { return };
        let obj = TagSet::OBJECT;
        if !NARROW_TESTS || have.intersect(obj).is_empty() || have.subset_of(obj) {
            return;
        }
        let Some(bpc) = self.next_pc else { return };
        if self.s.leaders.contains(&bpc) {
            return;
        }
        let Some(bop) = self.s.op_at(bpc) else { return };
        if !matches!(bop, JSOp::JumpIfTrue | JSOp::JumpIfFalse) {
            return;
        }
        let depth = self.st.len() - self.frame_len();
        if self.s.depths.at(bpc) != Some(u32::try_from(depth).unwrap()) {
            return;
        }
        let off = self.s.imms(bpc).next_int32().unwrap();
        let (taken, fall) = (bpc.branch(off), bpc + bop.len());
        let (cond_true, cond_false) = if bop == JSOp::JumpIfTrue { (taken, fall) } else { (fall, taken) };
        let st = self.st.clone();
        let saved = (self.cur, self.live);
        let fail = self.new_block();
        self.at(fail);
        let ops = self.exit_operands(bpc, &st);
        let eop = self.exit_op(bpc, false);
        self.term(eop, ops, vec![]);
        (self.cur, self.live) = saved;
        let r = self.pop();
        let c = self.truthy(r);
        let (tb, fb) = (self.new_block(), self.new_block());
        self.term(Opcode::Br, vec![c], vec![Self::goto(tb), Self::goto(fb)]);
        self.at(tb);
        let nb = self.new_block();
        let nv = self.f.add_param(nb, MType::val(obj));
        self.term(
            Opcode::GuardTags(obj),
            vec![x.v],
            vec![
                Edge {
                    block: nb,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(fail),
            ],
        );
        self.at(nb);
        let saved = self.st.clone();
        for y in self.st.iter_mut().filter(|y| y.v == x.v) {
            *y = Slot { v: nv, ty: Ty::Val(obj) };
        }
        self.jump_to(cond_true, Some(bpc));
        self.st = saved;
        self.at(fb);
        self.jump_to(cond_false, Some(bpc));
    }

    /// Branch on raw bool `c` to leaders `then` and `els`.
    fn branch(&mut self, c: mir::Value, then: Pc, els: Pc) {
        let from = Some(self.pc);
        if let mir::func::ValueDef::Result(i, _) = self.f.values[c].def {
            if let Opcode::ConstBool(b) = self.f.insts[i].op {
                return self.jump_to(if b { then } else { els }, from);
            }
        }
        match (self.edge_to(then, from), self.edge_to(els, from)) {
            (Some(t), Some(e)) => self.term(Opcode::Br, vec![c], vec![t, e]),
            _ => self.term(Opcode::Unreachable, vec![], vec![]),
        }
    }

    /// ToBoolean of `x` as a raw bool.
    fn truthy(&mut self, x: Slot) -> mir::Value {
        match x.ty {
            Ty::Dead => unreachable!("a dead slot is never read"),
            Ty::Bool => x.v,
            // A closure, a typed array or an object with a known layout never
            // emulates `undefined`. Another native object may (`document.all`).
            Ty::Obj(..) | Ty::ObjHint(_) | Ty::Ctor(..) | Ty::Ta(_) | Ty::Fn(_) | Ty::PrivateKey(_) => {
                self.inst(Opcode::ConstBool(true), vec![], Some(MType::Bool))
            }
            Ty::Native => {
                let v = self.boxed(x);
                self.inst(Opcode::JsToBool, vec![v], Some(MType::Bool))
            }
            Ty::I32 => {
                let z = self.const_i32(0);
                self.inst(
                    Opcode::Cmp(NumRepr::I32, Cc::Ne),
                    vec![x.v, z],
                    Some(MType::Bool),
                )
            }
            // Neither ±0 nor NaN: |x| > 0.
            Ty::F64 => {
                let a = self.inst(Opcode::Math(MathFn::Abs), vec![x.v], Some(MType::F64_TOP));
                let z = self.const_f64(0.0);
                self.inst(
                    Opcode::Cmp(NumRepr::F64, Cc::Gt),
                    vec![a, z],
                    Some(MType::Bool),
                )
            }
            // A boolean (a generic compare's or `instanceof`'s): its bit.
            Ty::Val(t) if t.is_nonempty_subset_of(TagSet::BOOLEAN) => {
                self.inst(Opcode::Unbox(UnboxKind::Bool), vec![x.v], Some(MType::Bool))
            }
            Ty::Val(_) => self.inst(Opcode::JsToBool, vec![x.v], Some(MType::Bool)),
        }
    }

    /// Whether boxed `x`'s tag is in `tags`, as a raw bool: a `guard.tags`
    /// whose failure edge merges back rather than exiting.
    fn tag_test(&mut self, x: mir::Value, tags: TagSet) -> mir::Value {
        let (t, e, j) = (self.new_block(), self.new_block(), self.new_block());
        let p = self.f.add_param(j, MType::Bool);
        self.f.add_param(t, MType::val(tags));
        self.term(
            Opcode::GuardTags(tags),
            vec![x],
            vec![
                Edge {
                    block: t,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(e),
            ],
        );
        for (b, val) in [(t, true), (e, false)] {
            self.at(b);
            let k = self.inst(Opcode::ConstBool(val), vec![], Some(MType::Bool));
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: j,
                    args: vec![EdgeArg::Value(k)],
                }],
            );
        }
        self.at(j);
        p
    }

    /// `!c` for a raw bool: a diamond.
    /// `x == null`: null or undefined, or an object that emulates
    /// `undefined`.
    fn loose_nullish(&mut self, x: Slot) -> mir::Value {
        let tags = x.ty.tags();
        let nullish = TagSet::prims(PRIM_NULL | PRIM_UNDEFINED);
        let v = self.boxed(x);
        if tags.intersect(TagSet::OBJECT).is_empty() {
            return self.tag_test(v, nullish);
        }
        let (o, prim, j) = (self.new_block(), self.new_block(), self.new_block());
        let r = self.f.add_param(j, MType::Bool);
        let ob = self.f.add_param(o, MType::OBJ_TOP);
        self.term(
            Opcode::GuardUnbox(UnboxKind::Obj),
            vec![v],
            vec![
                Edge {
                    block: o,
                    args: vec![EdgeArg::Out(0)],
                },
                Self::goto(prim),
            ],
        );
        self.at(o);
        let e = self.inst(Opcode::ObjEmulatesUndef, vec![ob], Some(MType::Bool));
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: j,
                args: vec![EdgeArg::Value(e)],
            }],
        );
        self.at(prim);
        let t = self.tag_test(v, nullish);
        self.term(
            Opcode::Jump,
            vec![],
            vec![Edge {
                block: j,
                args: vec![EdgeArg::Value(t)],
            }],
        );
        self.at(j);
        r
    }

    fn not(&mut self, c: mir::Value) -> mir::Value {
        let (t, e, j) = (self.new_block(), self.new_block(), self.new_block());
        let p = self.f.add_param(j, MType::Bool);
        self.term(Opcode::Br, vec![c], vec![Self::goto(t), Self::goto(e)]);
        for (b, val) in [(t, false), (e, true)] {
            self.at(b);
            let k = self.inst(Opcode::ConstBool(val), vec![], Some(MType::Bool));
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: j,
                    args: vec![EdgeArg::Value(k)],
                }],
            );
        }
        self.at(j);
        p
    }

    // --- the stack -------------------------------------------------------------

    fn push(&mut self, v: mir::Value, ty: Ty) {
        self.st.push(Slot { v, ty });
    }

    fn pop(&mut self) -> Slot {
        self.st.pop().expect("stack underflow")
    }

    fn top(&self) -> Slot {
        *self.st.last().expect("empty stack")
    }

    /// Slots before the operand stack: `this`, formals, locals, rval.
    fn frame_len(&self) -> usize {
        (2 + self.s.nargs + self.s.nlocals) as usize
    }

    /// Whether frame slot `ix` is written through: only the formals of a
    /// mapped `arguments`, which aliases them. Its frame copy then always
    /// holds its value, so exits leave it (§5.1). Everything else stays in
    /// its own representation, and exits write it.
    fn write_through(&self, ix: usize) -> bool {
        self.mapped() && ix >= 1 && ix <= self.s.nargs as usize
    }

    /// Assign frame slot `ix`, writing it through to the frame.
    fn set_frame_slot(&mut self, ix: usize, x: Slot) {
        if self.this_vals.contains(&x.v) {
            self.this_slots.insert(ix);
        } else {
            self.this_slots.remove(&ix);
        }
        match self.val_cls.get(&x.v) {
            Some(&c) => self.slot_cls.insert(ix, c),
            None => self.slot_cls.remove(&ix),
        };
        if self.args_placeholder == Some(x.v) || self.args_copies.contains(&x.v) {
            self.args_locals.insert(ix);
            self.f.frame.elided_args.insert(u32::try_from(ix).unwrap());
        }
        if x.ty != Ty::Dead && self.write_through(ix) {
            self.inst(Opcode::FrameStore(u32::try_from(ix).unwrap()), vec![x.v], None);
        }
        self.st[ix] = x;
    }

    fn arg_ix(&self, n: u32) -> usize {
        1 + n as usize
    }

    fn local_ix(&self, n: u32) -> usize {
        1 + (self.s.nargs + n) as usize
    }

    fn rval_ix(&self) -> usize {
        1 + (self.s.nargs + self.s.nlocals) as usize
    }

    // --- the walk ---------------------------------------------------------------

    fn build(&mut self) -> R<()> {
        self.entry();
        let ops = self.s.ops.clone();
        let mut i = 0;
        while i < ops.len() {
            let Op { pc, op } = ops[i];
            if self.s.leaders.contains(&pc) {
                if self.live {
                    let from = if i > 0 { Some(ops[i - 1].pc) } else { None };
                    self.jump_to(pc, from);
                }
                if let Some(tys) = self.enter(pc) {
                    let b = self.block_for(pc, Some(pc)).unwrap();
                    let mut params = self.f.blocks[b].params.clone().into_iter();
                    self.st = tys
                        .iter()
                        .map(|&ty| match ty {
                            Ty::Dead => Slot::dead(),
                            ty => Slot {
                                v: params.next().unwrap(),
                                ty,
                            },
                        })
                        .collect();
                    self.at(b);
                }
            }
            if self.live {
                if self.s.depths.at(pc)
                    != Some(u32::try_from(self.st.len() - self.frame_len()).unwrap())
                {
                    return Err(format!("BUG: stack depth at {pc} disagrees"));
                }
                self.pc = pc;
                self.f.cur_pc = pc.get() + 1;
                self.pre = self.st.clone();
                self.renames.clear();
                self.exit_blk = None;
                self.throw_blk = None;
                let entry_read = self.entry_end.is_none_or(|end| pc > end);
                if entry_read && self.s.leaders.contains(&pc) && self.s.ctx.known.exits(self.s.sid, pc) {
                    let b = self.exit_block(false);
                    self.term(Opcode::Jump, vec![], vec![Self::goto(b)]);
                    i += 1;
                    continue;
                }
                if let Some(&spread) = self.s.spreads.get(&pc) {
                    self.spread(spread);
                }
                if let Some(&end) = self.s.iter_starts.get(&pc) {
                    self.iter_start(end);
                }
                let built = if op == JSOp::GetGName { self.gname_path(&ops[i..])? } else { 0 };
                i += built;
                if built == 0 {
                    self.op(op)?;
                }
                if self.live && built == 0 && op == JSOp::GetGName {
                    let root = self.s.imms(pc).next_uint32().and_then(|n| self.s.syn_bids.get(&n).copied());
                    if let Some(root) = root {
                        self.path_vals.insert(self.top().v, (root, vec![]));
                    }
                }
                if self.live {
                    self.local_restamp(pc);
                    if op == JSOp::FunctionThis {
                        let v = self.top().v;
                        self.this_vals.insert(v);
                    }
                    if op == JSOp::GetProp {
                        let name = self.atom(self.s.imms(pc).next_uint32().unwrap())?;
                        let v = self.top().v;
                        self.prop_vals.insert(v, name);
                    }
                    // A property read's value class, hinted.
                    if matches!(op, JSOp::GetProp | JSOp::GetElem) {
                        self.hint_class(pc);
                    }
                }
            }
            i += 1;
        }
        if self.live {
            self.term(Opcode::Unreachable, vec![], vec![]);
        }
        self.f.cur_pc = 0;
        let headers: Vec<Pc> = self.preheaders.keys().copied().collect();
        for h in headers {
            if self.wants_onramp(h) {
                self.onramp_root(h);
            }
        }
        Ok(())
    }

    /// The onramp-root policy (`docs/BASELINE.md` §7): every outermost
    /// loop gets a root. An inner loop's root side-enters every loop around
    /// it, which adds a dispatch to each (`make_reducible`), so it gets one
    /// only when its outermost enclosing loop is small.
    fn wants_onramp(&self, h: Pc) -> bool {
        // Baseline has stored the rest array over an actual that would be read.
        if self.s.elided_rest.is_some() {
            return false;
        }
        let outer = self
            .s
            .loops
            .iter()
            .filter(|&(&hh, &e)| hh < h && h < e)
            .map(|(&hh, &e)| e.get() - hh.get())
            .max();
        match outer {
            None => true,
            // Inlined callees make the loops around it bigger than their
            // bytecode says.
            Some(_) if !self.f.inline_frames.is_empty() => false,
            // Each exit of a function with an elided `arguments` object
            // creates the object, so a root's exits are expensive.
            Some(_) if !self.f.frame.elided_args.is_empty() => false,
            Some(len) => len <= self.s.ctx.opts.inner_onramp_bytes(),
        }
    }

    /// The onramp root `O` for loop header `h` (§5.2): the frame at `h`,
    /// all `Val(⊤)`, guarded up to the preheader's param types. On
    /// success it enters the preheader; on failure it re-deopts at `h`
    /// with its own params.
    fn onramp_root(&mut self, h: Pc) {
        let tys = self.entry_types[&h].clone();
        let p = self.preheaders[&h];
        let o = self.new_block();
        self.f.roots.push(Root {
            kind: RootKind::Onramp(h),
            block: o,
        });
        let params: Vec<mir::Value> = tys
            .iter()
            .map(|_| self.f.add_param(o, MType::VAL_TOP))
            .collect();
        let depth = tys.len() - self.frame_len();
        self.f.frame.depths.insert(h, u32::try_from(depth).unwrap());
        let fail = self.new_block();
        self.at(fail);
        let (nargs, nlocals) = (self.s.nargs, self.s.nlocals);
        self.term(
            Opcode::Exit {
                pc: h,
                nargs,
                nlocals,
            },
            params.clone(),
            vec![],
        );
        self.at(o);
        let args = self.guard_to(&params, &tys, fail).into_iter().map(EdgeArg::Value).collect();
        self.term(Opcode::Jump, vec![], vec![Edge { block: p, args }]);
    }

    /// The `Resume` root for resume index `index` at landing `pc`: the
    /// frame as the resume restored it, all `Val(⊤)`, guarded up to the
    /// types the slots had at the yield (`before`, whose top `popped`
    /// values the yield consumed; the landing's three resume values are
    /// `Val(⊤)`). The walk goes on from there; a miss exits at the landing.
    fn resume_root(&mut self, index: u32, pc: Pc, before: &[Slot], popped: usize) -> R<()> {
        let fl = self.frame_len();
        let depth = self.s.depths.at(pc).ok_or("resume landing without a stack depth")? as usize;
        let saved = before.len() - fl - popped;
        if depth != saved + 3 {
            return Err(format!("BUG: resume landing {pc} at depth {depth}, not {}", saved + 3));
        }
        let live = self.s.live.get(&pc).cloned();
        let mut tys: Vec<Ty> = before[..fl + saved]
            .iter()
            .map(|x| match x.ty {
                Ty::PrivateKey(_) => Ty::Val(x.ty.tags()),
                t => t,
            })
            .collect();
        for (i, t) in tys.iter_mut().enumerate().take(fl) {
            if live.as_ref().is_some_and(|l| i < l.len() && !l[i]) {
                *t = Ty::Dead;
            }
        }
        tys.extend([Ty::Val(TagSet::ALL); 3]);
        let o = self.new_block();
        self.f.roots.push(Root {
            kind: RootKind::Resume { index, pc },
            block: o,
        });
        let params: Vec<mir::Value> = tys.iter().map(|_| self.f.add_param(o, MType::VAL_TOP)).collect();
        self.f.frame.depths.insert(pc, u32::try_from(depth).unwrap());
        let fail = self.new_block();
        self.at(fail);
        let (nargs, nlocals) = (self.s.nargs, self.s.nlocals);
        self.term(Opcode::Exit { pc, nargs, nlocals }, params.clone(), vec![]);
        self.at(o);
        // The frame holds exact values.
        self.wrapped.clear();
        let mut vals = self.guard_to(&params, &tys, fail).into_iter();
        self.st = tys
            .iter()
            .map(|&ty| match ty {
                Ty::Dead => Slot::dead(),
                ty => Slot {
                    v: vals.next().unwrap(),
                    ty,
                },
            })
            .collect();
        self.live = true;
        Ok(())
    }

    /// Guard root params `params` (all `Val(⊤)`, the frame) up to slot
    /// types `tys`, exiting to `fail` on a miss: one value per slot that is
    /// not dead, with `cur` at the block past the last guard.
    fn guard_to(&mut self, params: &[mir::Value], tys: &[Ty], fail: mir::Block) -> Vec<mir::Value> {
        let mut args = vec![];
        for (&v, &t) in params.iter().zip(tys) {
            let op = match t {
                Ty::Dead => continue,
                Ty::PrivateKey(_) => unreachable!("a root's slots are widened (`edge_to`)"),
                Ty::I32 => Some(Opcode::GuardUnbox(UnboxKind::I32)),
                Ty::F64 => Some(Opcode::GuardUnbox(UnboxKind::F64Num)),
                Ty::Bool => Some(Opcode::GuardUnbox(UnboxKind::Bool)),
                Ty::Val(tags) if tags == TagSet::ALL => None,
                Ty::Val(tags) => Some(Opcode::GuardTags(tags)),
                Ty::ObjHint(_) => Some(Opcode::GuardUnbox(UnboxKind::Obj)),
                Ty::Fn(k) => {
                    // An object, a function of script `k`; passed boxed.
                    let obj = TagSet::OBJECT;
                    let (b1, b2, b3) = (self.new_block(), self.new_block(), self.new_block());
                    let bv = self.f.add_param(b1, MType::val(obj));
                    self.term(
                        Opcode::GuardTags(obj),
                        vec![v],
                        vec![
                            Edge {
                                block: b1,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(b1);
                    let o = self.f.add_param(b2, MType::OBJ_TOP);
                    self.term(
                        Opcode::GuardUnbox(UnboxKind::Obj),
                        vec![bv],
                        vec![
                            Edge {
                                block: b2,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(b2);
                    self.f.add_param(b3, MType::Obj(ObjInfo::kind(ObjKind::Function(Some(k)))));
                    self.record_script(k);
                    self.term(
                        Opcode::GuardScript(k),
                        vec![o],
                        vec![
                            Edge {
                                block: b3,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(b3);
                    args.push(bv);
                    continue;
                }
                Ty::Native | Ty::Ta(_) => {
                    let o = self.guard_narrow(v, t, fail);
                    args.push(o);
                    continue;
                }
                Ty::Obj(keys, types, slots) => {
                    // Unbox, then the layout.
                    let ok = self.new_block();
                    let o = self.f.add_param(ok, MType::OBJ_TOP);
                    self.term(
                        Opcode::GuardUnbox(UnboxKind::Obj),
                        vec![v],
                        vec![
                            Edge {
                                block: ok,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(ok);
                    let ok = self.new_block();
                    let out = self.f.add_param(ok, t.mir());
                    self.term(
                        Opcode::GuardLayout { keys, types, slots, closed: false },
                        vec![o],
                        vec![
                            Edge {
                                block: ok,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(ok);
                    args.push(out);
                    continue;
                }
                Ty::Ctor(key, n, types) => {
                    // Unbox, then the construction state (§2.3).
                    let ok = self.new_block();
                    let o = self.f.add_param(ok, MType::OBJ_TOP);
                    self.term(
                        Opcode::GuardUnbox(UnboxKind::Obj),
                        vec![v],
                        vec![
                            Edge {
                                block: ok,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(ok);
                    let ok = self.new_block();
                    let out = self.f.add_param(ok, t.mir());
                    self.term(
                        Opcode::GuardCtor {
                            key: crate::ids::LayoutKey::new(key),
                            n,
                            types,
                        },
                        vec![o],
                        vec![
                            Edge {
                                block: ok,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(fail),
                        ],
                    );
                    self.at(ok);
                    args.push(out);
                    continue;
                }
            };
            let Some(op) = op else {
                args.push(v);
                continue;
            };
            let ok = self.new_block();
            let out = self.f.add_param(ok, t.mir());
            self.term(
                op,
                vec![v],
                vec![
                    Edge {
                        block: ok,
                        args: vec![EdgeArg::Out(0)],
                    },
                    Self::goto(fail),
                ],
            );
            self.at(ok);
            args.push(out);
        }
        args
    }

    /// `switch (x)` over string constants, as the bytecode spells each case:
    /// `Dup; String s; StrictEq; Case target` (true pops `x` and jumps,
    /// false keeps it), the next one after the fallthrough's `JumpTarget`. Where `SWITCH_STR_MIN` or more start at the `Dup` at
    /// `self.pc`, one `switch.str` decides them all: each case's edge
    /// without `x`, the default edge to the op after the last `Case` with
    /// it, and the fail edge an exit here, before the chain. The chain's
    /// other ops are then reached by no edge, and the walk skips them.
    /// Returns whether it took the `Dup`.
    fn string_switch(&mut self) -> R<bool> {
        let pc = self.pc;
        let mut cases: Vec<(u32, Pc)> = vec![];
        // `at`: the op after the last case's `Case` (the default's start);
        // the next case's `Dup` follows that fallthrough's `JumpTarget`.
        let mut at = pc;
        loop {
            let mut d = at;
            while !cases.is_empty() && self.s.op_at(d) == Some(JSOp::JumpTarget) {
                d = d + JSOp::JumpTarget.len();
            }
            let s_pc = d + JSOp::Dup.len();
            let e_pc = s_pc + JSOp::String.len();
            let c_pc = e_pc + JSOp::StrictEq.len();
            if self.s.op_at(d) != Some(JSOp::Dup)
                || self.s.op_at(s_pc) != Some(JSOp::String)
                || self.s.op_at(e_pc) != Some(JSOp::StrictEq)
                || self.s.op_at(c_pc) != Some(JSOp::Case)
            {
                break;
            }
            let idx = self.s.imms(s_pc).next_uint32().unwrap();
            let off = self.s.imms(c_pc).next_int32().unwrap();
            cases.push((idx, c_pc.branch(off)));
            at = c_pc + JSOp::Case.len();
        }
        if cases.len() < SWITCH_STR_MIN {
            return Ok(false);
        }
        let fail = self.exit_block(false);
        let x = self.top();
        let mut args = vec![self.boxed(x)];
        for &(idx, _) in &cases {
            let a = self.atom(idx)?;
            let s = self.inst(
                Opcode::ConstStr(a),
                vec![],
                Some(MType::Str(mir::types::StrInfo { atom: Some(a) })),
            );
            args.push(s);
        }
        let lval = self.pop();
        let mut edges = vec![];
        for &(_, target) in &cases {
            edges.push(self.edge_to(target, Some(pc)));
        }
        self.st.push(lval);
        edges.push(self.edge_to(at, Some(pc)));
        match edges.into_iter().collect::<Option<Vec<Edge>>>() {
            Some(mut edges) => {
                edges.push(Self::goto(fail));
                let n = u32::try_from(cases.len()).unwrap();
                self.term(Opcode::SwitchStr(n), args, edges);
            }
            None => self.term(Opcode::Unreachable, vec![], vec![]),
        }
        Ok(true)
    }

    /// Enter leader `pc`: its entry types are the table's (what back edges
    /// brought in earlier runs) joined with every forward edge of this run.
    /// Fills the pending trampolines. `None` if nothing reaches it.
    fn enter(&mut self, pc: Pc) -> Option<Vec<Ty>> {
        let pending = self.pending.remove(&pc).unwrap_or_default();
        let mut tys = self.table.get(&pc).cloned();
        for (_, t, _) in &pending {
            tys = Some(match tys {
                None => t.clone(),
                Some(mut a) => {
                    for (x, y) in a.iter_mut().zip(t) {
                        *x = x.join(*y);
                    }
                    a
                }
            });
        }
        let mut tys = tys?;
        self.s.depths.at(pc)?;
        // Slots guarded on the way into the loop (§10.2): native objects in
        // the loop, however they came in.
        for (i, t) in tys.iter_mut().enumerate() {
            if let Some(&n) = self.hoist.get(&(pc, i)) {
                if matches!(*t, Ty::Val(u) if TagSet::OBJECT.subset_of(u)) {
                    *t = n;
                }
            }
        }
        for (i, t) in tys.iter_mut().enumerate() {
            if *t == Ty::I32 && self.s.accumulators.contains(&(pc, i)) {
                *t = Ty::F64;
            }
        }
        // Slots dead here take no param.
        let live = &self.s.live[&pc];
        for (t, &l) in tys.iter_mut().zip(live) {
            if !l {
                *t = Ty::Dead;
            }
        }
        self.entry_types.insert(pc, tys.clone());
        let ctors = self.pending_ctors.remove(&pc).unwrap_or_default();
        // An object that every edge left in the same state is still in it. Not at a
        // loop, where the edges back to it aren't known yet.
        if !self.s.loops.contains_key(&pc) && !ctors.is_empty() {
            let block = self.block_for(pc, None)?;
            let mut params = self.f.blocks[block].params.clone().into_iter();
            for (i, _) in tys.iter().enumerate().filter(|(_, &t)| t != Ty::Dead) {
                let v = params.next().unwrap();
                if let Some(c) = ctors[0][i].filter(|_| ctors.iter().all(|c| c[i] == ctors[0][i])) {
                    self.ctor_hint.insert(v, c);
                }
            }
        }
        let saved = (self.cur, self.live);
        for (t, ttys, from) in pending {
            let target = self.block_for(pc, from).unwrap();
            self.at(t);
            let params = self.f.blocks[t].params.clone();
            let mut params = params.into_iter();
            // The edge's frame, for a hoisted guard's exit (at `pc`,
            // before the loop runs).
            let frame: Vec<Slot> = {
                let mut ps = self.f.blocks[t].params.clone().into_iter();
                ttys.iter()
                    .map(|&ty| match ty {
                        Ty::Dead => Slot::dead(),
                        ty => Slot {
                            v: ps.next().unwrap(),
                            ty,
                        },
                    })
                    .collect()
            };
            let mut exit_b = None;
            let mut args = vec![];
            for (&from_ty, &to_ty) in ttys.iter().zip(&tys) {
                let v = if from_ty == Ty::Dead {
                    None
                } else {
                    params.next()
                };
                if to_ty == Ty::Dead {
                    continue;
                }
                let v = v.expect("a slot live at a block is live on each edge into it");
                // The block takes the narrow type of a check that moved ahead of
                // its loop. A slot can enter with another type, also a raw object.
                if from_ty != to_ty && matches!(to_ty, Ty::Native | Ty::Ta(_)) {
                    let v = self.boxed(Slot { v, ty: from_ty });
                    let fail = *exit_b.get_or_insert_with(|| {
                        let here = self.cur;
                        let b = self.new_block();
                        self.at(b);
                        let ops = self.exit_operands(pc, &frame);
                        let eop = self.exit_op(pc, false);
                        self.term(eop, ops, vec![]);
                        self.at(here);
                        b
                    });
                    let o = self.guard_narrow(v, to_ty, fail);
                    args.push(EdgeArg::Value(o));
                    continue;
                }
                args.push(EdgeArg::Value(self.convert(Slot { v, ty: from_ty }, to_ty)));
            }
            self.term(
                Opcode::Jump,
                vec![],
                vec![Edge {
                    block: target,
                    args,
                }],
            );
        }
        (self.cur, self.live) = saved;
        Some(tys)
    }

    /// The entry root: callee, `this`, formals. Formals with a claim are
    /// guarded at their definition; locals and rval start undefined.
    fn entry(&mut self) {
        let b0 = self.cur;
        self.f.roots.push(Root {
            kind: RootKind::Entry,
            block: b0,
        });
        let callee = MType::Obj(ObjInfo::kind(ObjKind::Function(Some(self.s.sid))));
        self.f.add_param(b0, callee);
        let all = Ty::Val(TagSet::ALL);
        // An object under construction the inlining `new` or call passes.
        let this_ty = match (self.s.this_ctor, self.s.this_obj) {
            (Some((k, n, t)), _) => Ty::Ctor(k, n, t),
            // A published object of a proven type the inlining call passes.
            (None, Some((lo, hi, t, sl))) => Ty::Obj(
                KeyRange {
                    lo: crate::ids::LayoutKey::new(lo),
                    hi: crate::ids::LayoutKey::new(hi),
                },
                t,
                sl,
            ),
            (None, None) => all,
        };
        let this = self.f.add_param(b0, this_ty.mir());
        self.st.push(Slot { v: this, ty: this_ty });
        for i in 0..self.s.nargs {
            // A closure the inlining call passes (`formal_fns`).
            let ty = match self.s.formal_fns.get(i as usize) {
                Some(&Some(k)) => Ty::Fn(k),
                _ => all,
            };
            let t = match ty {
                Ty::Fn(k) if !self.s.loops.is_empty() && self.s.direct_ok(k) => self.checked_fn(k),
                _ => ty.mir(),
            };
            let v = self.f.add_param(b0, t);
            self.st.push(Slot { v, ty });
            // The formal's advisory class (unguarded
            // until a typed access checks it).
            let key = (self.s.sid, ArgIndex::new(i + 1));
            if let Some(&(lo, hi)) = self.s.ctx.facts.arg_cls.get(&key) {
                if lo == hi && !self.s.script.has_mapped_args {
                    self.slot_cls.insert(self.st.len() - 1, lo.get());
                }
            }
        }
        let undef = self.const_val(ConstVal::Undefined);
        let uty = Ty::Val(TagSet::prims(PRIM_UNDEFINED));
        for _ in 0..=self.s.nlocals {
            self.st.push(Slot { v: undef, ty: uty });
        }
        self.pc = Pc::new(0);
        self.pre = self.st.clone();
        if self.mapped() {
            // First, before anything can exit: baseline, resumed, reads
            // the formals through it.
            self.js_static(Opcode::ArgsObject, vec![], MType::val(TagSet::OBJECT));
        }
        for i in 0..self.s.nargs {
            if self.mapped() {
                break;
            }
            let (op, ty) = match self.s.arg_claim(i) {
                Ty::I32 => (Opcode::GuardUnbox(UnboxKind::I32), Ty::I32),
                Ty::F64 => (Opcode::GuardUnbox(UnboxKind::F64Num), Ty::F64),
                _ => continue,
            };
            let ix = self.arg_ix(i);
            let v = self.guard(op, vec![self.st[ix].v], ty.mir());
            self.st[ix] = Slot { v, ty };
        }
        self.jump_to(Pc::new(0), None);
    }

    fn op(&mut self, op: JSOp) -> R<()> {
        use JSOp::*;
        let pc = self.pc;
        self.next_pc = Some(pc + op.len());
        self.ta_poly_site = false;
        self.store_mask = None;
        let mut p = self.s.imms(pc);
        let int_ty = Ty::I32;
        match op {
            // (`DebugLeaveLexicalEnv` only matters to a debugger; so does
            // `Debugger`, a no-op with none attached, as in baseline.)
            Nop | Lineno | JumpTarget | LoopHead | NopDestructuring | NopIsAssignOp
            | DebugLeaveLexicalEnv | Debugger => {}
            // A try block's code is ordinary code: a throw in it exits
            // (`exit.throw`) and baseline takes the pc's handler. The catch
            // code, entered only by a throw, is never reached here.
            Try | TryDestructuring => {}
            // A finally block's start: a marker. MIR runs only its normal
            // entry (a throw exits, and baseline's unwind enters it
            // throwing), whose rethrow arm is therefore baseline's too.
            Finally => {}
            ThrowWithStack => {
                let b = self.exit_block(false);
                self.term(Opcode::Jump, vec![], vec![Self::goto(b)]);
            }

            Undefined => {
                let v = self.const_val(ConstVal::Undefined);
                self.push(v, Ty::Val(TagSet::prims(PRIM_UNDEFINED)));
            }
            Null => {
                let v = self.const_val(ConstVal::Null);
                self.push(v, Ty::Val(TagSet::prims(PRIM_NULL)));
            }
            True | False => {
                let v = self.inst(Opcode::ConstBool(op == True), vec![], Some(MType::Bool));
                self.push(v, Ty::Bool);
            }
            Zero | One | Int8 | Uint16 | Uint24 | Int32 => {
                let n: i32 = match op {
                    Zero => 0,
                    One => 1,
                    Int8 => p.next_int8().unwrap().into(),
                    Uint16 => p.next_uint16().unwrap().into(),
                    Uint24 => p.next_uint24().unwrap() as i32,
                    _ => p.next_int32().unwrap(),
                };
                let v = self.const_i32(n);
                self.push(v, int_ty);
            }
            Double => {
                let x = f64::from_bits(p.next_uint64().unwrap());
                let v = self.const_f64(x);
                self.push(v, Ty::F64);
            }
            Uninitialized => {
                let v = self.const_val(ConstVal::Uninitialized);
                self.push(v, Ty::Val(TagSet::MAGIC));
            }
            Void => {
                self.pop();
                let v = self.const_val(ConstVal::Undefined);
                self.push(v, Ty::Val(TagSet::prims(PRIM_UNDEFINED)));
            }

            // --- frame ---
            GetLocal => {
                let n = p.next_uint24().unwrap();
                let ix = self.local_ix(n);
                let x = self.st[ix];
                // A read of the elided arguments object's local: an exit
                // before the op consuming it makes the object for it too.
                if self.args_locals.contains(&ix) {
                    self.args_copies.insert(x.v);
                }
                if let Some(&c) = self.slot_cls.get(&ix) {
                    self.val_cls.insert(x.v, c);
                }
                if self.this_slots.contains(&ix) {
                    self.this_vals.insert(x.v);
                }
                self.st.push(x);
            }
            SetLocal | InitLexical => {
                let n = p.next_uint24().unwrap();
                let ix = self.local_ix(n);
                let x = self.top();
                self.set_frame_slot(ix, x);
            }
            // With an unmapped `arguments` (or none to map), a formal's
            // frame slot is the formal.
            // A mapped `arguments` object aliases the formals: they are
            // its (baseline's reads and writes too).
            GetArg if self.mapped() => {
                let n = u32::from(p.next_uint16().unwrap());
                let v = self.inst(Opcode::ArgsMapped(n), vec![], Some(MType::VAL_TOP));
                self.push(v, Ty::Val(TagSet::ALL));
            }
            GetArg | GetFrameArg => {
                let n = u32::from(p.next_uint16().unwrap());
                let ix = self.arg_ix(n);
                let x = self.st[ix];
                if self.args_locals.contains(&ix) {
                    self.args_copies.insert(x.v);
                }
                if let Some(&c) = self.slot_cls.get(&ix) {
                    self.val_cls.insert(x.v, c);
                }
                self.st.push(x);
            }
            ToString if RT_OPS => {
                // A string is its own ToString.
                let v = self.top();
                if !v.ty.tags().is_nonempty_subset_of(TagSet::STRING) {
                    let v = self.pop();
                    let x = self.boxed(v);
                    let r = self.js(Opcode::JsRt(RtOp::ToString), vec![x], MType::val(TagSet::STRING));
                    self.push(r, Ty::Val(TagSet::STRING));
                }
            }
            BuiltinObject if RT_OPS => {
                let kind = u32::from(p.next_uint8().unwrap());
                let r = self.js(Opcode::JsRt(RtOp::BuiltinObject(kind)), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            Symbol if RT_OPS => {
                let code = u32::from(p.next_uint8().unwrap());
                let sym = TagSet::prims(crate::opsem::PRIM_SYMBOL);
                let r = self.js(Opcode::JsRt(RtOp::Symbol(code)), vec![], MType::val(sym));
                self.push(r, Ty::Val(sym));
            }
            GetIntrinsic if RT_OPS => {
                // A realm constant, from its cell once armed.
                let a = self.atom(p.next_uint32().unwrap())?;
                let r = self.js(Opcode::JsRt(RtOp::Intrinsic(a)), vec![], MType::VAL_TOP);
                self.intrinsic_vals.insert(r, a);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            RegExp if RT_OPS => {
                let idx = p.next_uint32().unwrap();
                let r = self.js(Opcode::JsRt(RtOp::RegExp(idx)), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            InitPropGetter | InitHiddenPropGetter | InitPropSetter | InitHiddenPropSetter if RT_OPS => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let kind = u32::from(matches!(op, InitPropSetter | InitHiddenPropSetter))
                    | (u32::from(matches!(op, InitHiddenPropGetter | InitHiddenPropSetter)) << 1);
                let f = self.pop();
                let o = self.top();
                let (x, y) = (self.boxed(o), self.boxed(f));
                self.js_void(Opcode::JsRt(RtOp::InitPropGetSet(a, kind)), vec![x, y]);
            }
            SetArg if self.mapped() => {
                let n = u32::from(p.next_uint16().unwrap());
                let x = self.top();
                let v = self.boxed(x);
                self.inst(Opcode::ArgsMappedSet(n), vec![v], None);
            }
            SetArg => {
                let n = u32::from(p.next_uint16().unwrap());
                let ix = self.arg_ix(n);
                let x = self.top();
                self.set_frame_slot(ix, x);
            }
            GetRval => {
                let x = self.st[self.rval_ix()];
                self.st.push(x);
            }
            SetRval => {
                let x = self.pop();
                let ix = self.rval_ix();
                self.set_frame_slot(ix, x);
            }
            GetAliasedVar | GetAliasedDebugVar => {
                let hops = p.next_uint16().unwrap();
                let slot = p.next_uint24().unwrap();
                // The function's own `this`, which its closures use: the
                // frame has it, with what is known about it.
                let (source, script) = (self.s.ctx.source, self.s.script);
                let scope = crate::source::aliased_scope_at(source, script, pc, hops);
                if script.strict
                    && !script.is_generator_or_async
                    && scope.is_some_and(|s| crate::source::this_binding(source, script) == Some((s, slot)))
                {
                    let x = self.st[0];
                    self.this_vals.insert(x.v);
                    self.st.push(x);
                    return Ok(());
                }
                if let Some(name) = scope.and_then(|s| self.s.ctx.facts.private_names.of_binding(s, slot)) {
                    if let Some(key) = self.private_key(hops, name) {
                        self.st.push(key);
                        return Ok(());
                    }
                }
                let e = self.env_at(hops);
                let v = self.inst(
                    Opcode::EnvLoad(crate::ids::EnvSlot::new(slot)),
                    vec![e],
                    Some(MType::VAL_TOP),
                );
                self.push(v, Ty::Val(TagSet::ALL));
                let claim = self.s.ctx.facts.aliased_sites.get(&self.site(pc)).copied();
                self.guard_result(claim.unwrap_or_default(), pc + op.len(), true);
            }
            SetAliasedVar | InitAliasedLexical => {
                let hops = p.next_uint16().unwrap();
                let slot = p.next_uint24().unwrap();
                let x = self.top();
                let v = self.boxed(x);
                let e = self.env_at(hops);
                self.inst(Opcode::EnvStore(crate::ids::EnvSlot::new(slot)), vec![e, v], None);
            }
            Lambda => {
                let index = p.next_uint32().unwrap();
                let e = self.env_at(0);
                let r = self.js_static(Opcode::JsLambda(index), vec![e], MType::val(TagSet::OBJECT));
                let ty = match self.s.script.gcthings.get(index as usize) {
                    Some(&gc) if !gc.is_other() && CALL_KNOWN_FNS => match self.s.ctx.source.object(gc) {
                        // The function gcthing names its script.
                        crate::source::SourceObject::Object(o) => match o.script {
                            Some(k) => Ty::Fn(ScriptId::new(k.id())),
                            None => Ty::Val(TagSet::OBJECT),
                        },
                        crate::source::SourceObject::Script(_) => Ty::Fn(ScriptId::new(gc.id())),
                        _ => Ty::Val(TagSet::OBJECT),
                    },
                    _ => Ty::Val(TagSet::OBJECT),
                };
                self.push(r, ty);
            }
            CheckLexical | CheckAliasedLexical | CheckThis => {
                // The top may be the TDZ sentinel only if its type admits
                // magic; then guard it away (baseline throws on failure).
                let x = self.top();
                if let Ty::Val(t) = x.ty {
                    if t.magic {
                        let js = TagSet { magic: false, ..t };
                        if js.is_empty() {
                            // Always uninitialized: baseline throws the
                            // ReferenceError at this pc.
                            let b = self.exit_block(false);
                            self.term(Opcode::Jump, vec![], vec![Self::goto(b)]);
                            return Ok(());
                        }
                        let v = self.guard(Opcode::GuardTags(js), vec![x.v], MType::val(js));
                        self.st.pop();
                        self.push(v, Ty::Val(js));
                    }
                }
            }

            // --- stack ---
            Pop => {
                self.pop();
            }
            PopN => {
                let n = p.next_uint16().unwrap();
                for _ in 0..n {
                    self.pop();
                }
            }
            Dup if SWITCH_STR && self.string_switch()? => {}
            Dup => {
                let x = self.top();
                self.st.push(x);
            }
            Dup2 => {
                let n = self.st.len();
                let (a, b) = (self.st[n - 2], self.st[n - 1]);
                self.st.push(a);
                self.st.push(b);
            }
            DupAt => {
                let n = p.next_uint24().unwrap() as usize;
                let x = self.st[self.st.len() - 1 - n];
                self.st.push(x);
            }
            Swap => {
                let n = self.st.len();
                self.st.swap(n - 1, n - 2);
            }
            Pick => {
                let n = usize::from(p.next_uint8().unwrap());
                let ix = self.st.len() - 1 - n;
                let x = self.st.remove(ix);
                self.st.push(x);
            }
            Unpick => {
                let n = usize::from(p.next_uint8().unwrap());
                let x = self.pop();
                let ix = self.st.len() - n;
                self.st.insert(ix, x);
            }

            // --- arithmetic ---
            Add | Sub | Mul => {
                let b = self.pop();
                let a = self.pop();
                let arith = match op {
                    Add => ArithOp::Add,
                    Sub => ArithOp::Sub,
                    _ => ArithOp::Mul,
                };
                // An operand that wrapped is only right for int32 arithmetic.
                let (a, b) = match (a.ty.num(), b.ty.num()) {
                    (Some(Num::I32), Some(Num::I32)) => (a, b),
                    _ => {
                        let [pa, pb] = self.s.wrap_operands[&pc];
                        (self.exact(pa).unwrap_or(a), self.exact(pb).unwrap_or(b))
                    }
                };
                match (a.ty.num(), b.ty.num()) {
                    (Some(Num::I32), Some(Num::I32))
                        if self.s.wrap_ok.contains(&pc) =>
                    {
                        // Only ToInt32 of the result is ever observed.
                        let (x, y) = (self.as_i32(a), self.as_i32(b));
                        self.wrapped.insert(pc, (arith, [x, y]));
                        let r = self.inst(Opcode::I32Wrap(arith), vec![x, y], Some(MType::I32_TOP));
                        self.push(r, Ty::I32);
                    }
                    (Some(Num::I32), Some(Num::I32))
                        if arith != ArithOp::Mul || !(self.large_factor(a) || self.large_factor(b)) =>
                    {
                        let (x, y) = (self.as_i32(a), self.as_i32(b));
                        let r = self.int_arith(arith, x, y);
                        self.push(r, Ty::I32);
                    }
                    (Some(_), Some(_)) => {
                        let (x, y) = (self.as_f64(a), self.as_f64(b));
                        let fop = match arith {
                            ArithOp::Add => F64Op::Add,
                            ArithOp::Sub => F64Op::Sub,
                            ArithOp::Mul => F64Op::Mul,
                            ArithOp::Rem => unreachable!("`%` has its own arm"),
                        };
                        let r = self.inst(Opcode::F64Arith(fop), vec![x, y], Some(MType::F64_TOP));
                        self.push(r, Ty::F64);
                    }
                    _ if op == Sub && self.f64_or_prim(F64Op::Sub, JsBinop::Sub, a, b) => {}
                    _ if op == Mul && self.f64_or_prim(F64Op::Mul, JsBinop::Mul, a, b) => {}
                    _ => {
                        let (x, y) = (self.boxed_any_num(a), self.boxed_any_num(b));
                        // Neither operand a BigInt or an object (whose
                        // valueOf might give one): a Number, or a TypeError.
                        // For `+`, neither a string or an object either (no
                        // concatenation) for a numeric result.
                        let free = |s: Slot, t: TagSet| s.ty.tags().intersect(t).is_empty();
                        let big = TagSet::prims(PRIM_BIGINT).union(TagSet::OBJECT);
                        let no_big = free(a, big) || free(b, big);
                        let strish = TagSet::STRING.union(TagSet::OBJECT);
                        let numeric = TagSet::prims(crate::opsem::NUM | PRIM_BIGINT);
                        let arith = if no_big { TagSet::NUMBER } else { numeric };
                        let (jop, tags) = match op {
                            Add if free(a, strish) && free(b, strish) => (Opcode::JsAdd, arith),
                            Add => (Opcode::JsAdd, numeric.union(TagSet::STRING)),
                            Sub => (Opcode::JsBinop(JsBinop::Sub), arith),
                            _ => (Opcode::JsBinop(JsBinop::Mul), arith),
                        };
                        let r = self.prim_or_js(jop, vec![x, y], MType::val(tags));
                        self.push(r, Ty::Val(tags));
                    }
                }
            }
            Div => {
                let b = self.pop();
                let a = self.pop();
                if a.ty.num().is_some() && b.ty.num().is_some() {
                    let (x, y) = (self.as_f64(a), self.as_f64(b));
                    let r = self.inst(
                        Opcode::F64Arith(F64Op::Div),
                        vec![x, y],
                        Some(MType::F64_TOP),
                    );
                    self.push(r, Ty::F64);
                } else if !self.f64_or_prim(F64Op::Div, JsBinop::Div, a, b) {
                    self.js_binop(JsBinop::Div, a, b);
                }
            }
            Mod => {
                let b = self.pop();
                let a = self.pop();
                match (a.ty.num(), b.ty.num()) {
                    (Some(Num::I32), Some(Num::I32)) => {
                        let (x, y) = (self.as_i32(a), self.as_i32(b));
                        let r = self.int_arith(ArithOp::Rem, x, y);
                        self.push(r, Ty::I32);
                    }
                    (Some(_), Some(_)) => {
                        let (x, y) = (self.as_f64(a), self.as_f64(b));
                        let r = self.inst(Opcode::F64Arith(F64Op::Mod), vec![x, y], Some(MType::F64_TOP));
                        self.push(r, Ty::F64);
                    }
                    _ => self.js_binop(JsBinop::Mod, a, b),
                }
            }
            Pow => {
                let b = self.pop();
                let a = self.pop();
                self.js_binop(JsBinop::Pow, a, b);
            }
            BitAnd | BitOr | BitXor | Lsh | Rsh => {
                let b = self.pop();
                let a = self.pop();
                if a.ty.num().is_some() && b.ty.num().is_some() {
                    let (x, y) = (self.to_int32(a), self.to_int32(b));
                    let bop = match op {
                        BitAnd => BitOp::And,
                        BitOr => BitOp::Or,
                        BitXor => BitOp::Xor,
                        Lsh => BitOp::Shl,
                        _ => BitOp::Shr,
                    };
                    let t = self.sig_result(&Opcode::I32Bit(bop), &[x, y]);
                    let r = self.inst(Opcode::I32Bit(bop), vec![x, y], Some(t));
                    self.push(r, Ty::I32);
                } else {
                    let (k, bop) = match op {
                        BitAnd => (JsBinop::BitAnd, BitOp::And),
                        BitOr => (JsBinop::BitOr, BitOp::Or),
                        BitXor => (JsBinop::BitXor, BitOp::Xor),
                        Lsh => (JsBinop::Lsh, BitOp::Shl),
                        _ => (JsBinop::Rsh, BitOp::Shr),
                    };
                    if !self.bits_or_prim(Opcode::I32Bit(bop), k, a, b) {
                        self.js_binop(k, a, b);
                    }
                }
            }
            Ursh => {
                let b = self.pop();
                let a = self.pop();
                if a.ty.num().is_some() && b.ty.num().is_some() {
                    let small = self.shifts_to_int32(b);
                    let (x, y) = (self.to_int32(a), self.to_int32(b));
                    let r = self.ushr(x, y, small);
                    self.push(r.v, r.ty);
                } else if !self.bits_or_prim(Opcode::I32Ushr, JsBinop::Ursh, a, b) {
                    self.js_binop(JsBinop::Ursh, a, b);
                }
            }
            Inc | Dec => {
                let a = self.pop();
                match a.ty.num() {
                    Some(Num::I32) => {
                        let x = self.as_i32(a);
                        let one = self.const_i32(1);
                        let k = if op == Inc {
                            ArithOp::Add
                        } else {
                            ArithOp::Sub
                        };
                        let r = self.guard(Opcode::I32Ovf(k), vec![x, one], MType::I32_TOP);
                        self.push(r, Ty::I32);
                    }
                    Some(Num::F64) => {
                        let x = self.as_f64(a);
                        let one = self.const_f64(1.0);
                        let k = if op == Inc { F64Op::Add } else { F64Op::Sub };
                        let r = self.inst(Opcode::F64Arith(k), vec![x, one], Some(MType::F64_TOP));
                        self.push(r, Ty::F64);
                    }
                    None => {
                        let u = if op == Inc { JsUnop::Inc } else { JsUnop::Dec };
                        self.js_unop(u, a);
                    }
                }
            }
            Neg => {
                let a = self.pop();
                match a.ty.num() {
                    // -x as x * -1: fails on INT32_MIN and on 0 (-0).
                    Some(Num::I32) => {
                        let x = self.as_i32(a);
                        let m1 = self.const_i32(-1);
                        let r =
                            self.guard(Opcode::I32Ovf(ArithOp::Mul), vec![x, m1], MType::I32_TOP);
                        self.push(r, Ty::I32);
                    }
                    Some(Num::F64) => {
                        let x = self.as_f64(a);
                        let r = self.inst(Opcode::F64Neg, vec![x], Some(MType::F64_TOP));
                        self.push(r, Ty::F64);
                    }
                    None => self.js_unop(JsUnop::Neg, a),
                }
            }
            BitNot => {
                let a = self.pop();
                if a.ty.num().is_some() {
                    let x = self.to_int32(a);
                    let m1 = self.const_i32(-1);
                    let r = self.inst(
                        Opcode::I32Bit(BitOp::Xor),
                        vec![x, m1],
                        Some(MType::I32_TOP),
                    );
                    self.push(r, Ty::I32);
                } else {
                    self.js_unop(JsUnop::BitNot, a);
                }
            }
            Pos | ToNumeric => {
                let a = self.top();
                if a.ty.num().is_none() {
                    self.pop();
                    if op == Pos {
                        self.js_unop(JsUnop::Pos, a);
                    } else {
                        let tags = TagSet::prims(crate::opsem::NUM | PRIM_BIGINT);
                        let x = self.boxed(a);
                        let r = self.prim_or_js(Opcode::JsToNumeric, vec![x], MType::val(tags));
                        self.push(r, Ty::Val(tags));
                    }
                }
            }

            // --- compares ---
            Lt | Le | Gt | Ge | Eq | Ne | StrictEq | StrictNe => {
                let b = self.pop();
                let a = self.pop();
                let (cc, jcc) = match op {
                    Lt => (Cc::Lt, JsCc::Lt),
                    Le => (Cc::Le, JsCc::Le),
                    Gt => (Cc::Gt, JsCc::Gt),
                    Ge => (Cc::Ge, JsCc::Ge),
                    Eq => (Cc::Eq, JsCc::Eq),
                    Ne => (Cc::Ne, JsCc::Ne),
                    StrictEq => (Cc::Eq, JsCc::StrictEq),
                    _ => (Cc::Ne, JsCc::StrictNe),
                };
                if let Some((x, ty)) = self.typeof_test(a, b).or_else(|| self.typeof_test(b, a)) {
                    let negate = match op {
                        Eq | StrictEq => Some(0),
                        Ne | StrictNe => Some(0x80),
                        _ => None,
                    };
                    if let Some(n) = negate {
                        self.typeof_eq(x, ty | n);
                        return Ok(());
                    }
                }
                // Against a null or undefined constant: tag tests, which
                // run no user code (no fence).
                // A strict comparison needs a constant that is known to be one
                // of the two: `null` and `undefined` aren't strictly equal.
                let strict = matches!(op, StrictEq | StrictNe);
                let nullish = |t: Ty| {
                    let tags = t.tags();
                    !tags.is_empty()
                        && tags.subset_of(TagSet::prims(PRIM_NULL | PRIM_UNDEFINED))
                        && (!strict
                            || tags == TagSet::prims(PRIM_NULL)
                            || tags == TagSet::prims(PRIM_UNDEFINED))
                };
                let equality = matches!(op, Eq | Ne | StrictEq | StrictNe);
                let konst = if equality && nullish(b.ty) {
                    Some((a, b))
                } else if equality && nullish(a.ty) {
                    Some((b, a))
                } else {
                    None
                };
                if let Some((x, k)) = konst {
                    let negate = matches!(op, Ne | StrictNe);
                    let exact = if matches!(op, StrictEq | StrictNe) {
                        Some(k.ty.tags())
                    } else if x.ty.tags().intersect(TagSet::OBJECT).is_empty() {
                        Some(TagSet::prims(PRIM_NULL | PRIM_UNDEFINED))
                    } else {
                        None
                    };
                    if exact.is_some_and(|t| self.fuse_test(x, t, negate)) {
                        return Ok(());
                    }
                    let r = if matches!(op, StrictEq | StrictNe) {
                        let v = self.boxed(x);
                        self.tag_test(v, k.ty.tags())
                    } else {
                        self.loose_nullish(x)
                    };
                    let r = if matches!(op, Ne | StrictNe) { self.not(r) } else { r };
                    self.push(r, Ty::Bool);
                    return Ok(());
                }
                let r = match (a.ty.num(), b.ty.num()) {
                    (Some(Num::I32), Some(Num::I32)) => {
                        let (x, y) = (self.as_i32(a), self.as_i32(b));
                        self.inst(Opcode::Cmp(NumRepr::I32, cc), vec![x, y], Some(MType::Bool))
                    }
                    (Some(_), Some(_)) => {
                        let (x, y) = (self.as_f64(a), self.as_f64(b));
                        self.inst(Opcode::Cmp(NumRepr::F64, cc), vec![x, y], Some(MType::Bool))
                    }
                    _ => {
                        let (x, y) = (self.boxed_any_num(a), self.boxed_any_num(b));
                        self.prim_or_js(Opcode::JsCompare(jcc), vec![x, y], MType::Bool)
                    }
                };
                self.push(r, Ty::Bool);
            }
            Not => {
                let a = self.pop();
                let t = self.truthy(a);
                let r = self.not(t);
                self.push(r, Ty::Bool);
            }

            // --- control ---
            Goto => {
                let off = p.next_int32().unwrap();
                self.jump_to(pc.branch(off), Some(pc));
            }
            JumpIfFalse | JumpIfTrue => {
                let off = p.next_int32().unwrap();
                let c = self.pop();
                let t = self.truthy(c);
                let (target, next) = (pc.branch(off), pc + op.len());
                if op == JumpIfTrue {
                    self.branch(t, target, next);
                } else {
                    self.branch(t, next, target);
                }
            }
            And | Or => {
                let off = p.next_int32().unwrap();
                let c = self.top();
                let t = self.truthy(c);
                let (target, next) = (pc.branch(off), pc + op.len());
                if op == Or {
                    self.branch(t, target, next);
                } else {
                    self.branch(t, next, target);
                }
            }
            Return => {
                let x = self.pop();
                let v = self.boxed(x);
                self.note_this_out(x);
                self.ctor_stamp(x);
                self.return_restamps();
                self.term(Opcode::Return, vec![v], vec![]);
            }
            RetRval => {
                let x = self.st[self.rval_ix()];
                let v = self.boxed(x);
                self.note_this_out(x);
                self.ctor_stamp(x);
                self.return_restamps();
                self.term(Opcode::Return, vec![v], vec![]);
            }

            FunctionThis => {
                // An inlined field initializer whose closures use `this`: its
                // environment (`inline_eligible`). A function that isn't
                // inlined makes it on entry.
                let script = self.s.script;
                if self.s.ictx.depth > 0
                    && crate::wasm::baseline::needs_env(script)
                    && crate::wasm::baseline::env_is_call_object(self.s.ctx.source, script)
                {
                    let e = self.js_static(Opcode::CallEnv, vec![], MType::val(TagSet::OBJECT));
                    self.inst(Opcode::EnvSet, vec![e], None);
                }
                let x = self.st[0];
                if self.s.script.strict || x.ty.tags().is_nonempty_subset_of(TagSet::OBJECT) {
                    self.st.push(x);
                } else {
                    // Sloppy: an object `this` is itself; anything else is
                    // boxed (null and undefined become the global `this`).
                    self.demote_for_generic_arm(1);
                    let obj = TagSet::OBJECT;
                    let (t, e, j) = (self.new_block(), self.new_block(), self.new_block());
                    let p = self.f.add_param(t, MType::val(obj));
                    let r = self.f.add_param(j, MType::val(obj));
                    let v = self.boxed(x);
                    self.term(
                        Opcode::GuardTags(obj),
                        vec![v],
                        vec![
                            Edge {
                                block: t,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(e),
                        ],
                    );
                    self.at(t);
                    self.term(
                        Opcode::Jump,
                        vec![],
                        vec![Edge {
                            block: j,
                            args: vec![EdgeArg::Value(p)],
                        }],
                    );
                    self.at(e);
                    let b = self.js_static(Opcode::JsBoxThis, vec![v], MType::val(obj));
                    self.term(
                        Opcode::Jump,
                        vec![],
                        vec![Edge {
                            block: j,
                            args: vec![EdgeArg::Value(b)],
                        }],
                    );
                    self.at(j);
                    self.push(r, Ty::Val(obj));
                }
                self.guard_this_layout();
            }
            String => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let s = self.inst(
                    Opcode::ConstStr(a),
                    vec![],
                    Some(MType::Str(mir::types::StrInfo { atom: Some(a) })),
                );
                let x = Slot {
                    v: s,
                    ty: Ty::Val(TagSet::STRING),
                };
                let t = mir::ops::box_type(&self.f.ty(s)).expect("strings box");
                let v = self.inst(Opcode::Box, vec![x.v], Some(t));
                let v = self.weaken(v, MType::val(TagSet::STRING));
                self.push(v, Ty::Val(TagSet::STRING));
            }
            BindUnqualifiedGName => {
                let index = p.next_uint32().unwrap();
                let a = self.atom(index)?;
                if let Some(&slot) = self.s.syn_bids.get(&index).filter(|_| TYPED_GNAMES) {
                    // The target of an assignment to a syntactic global is
                    // the object that holds it, if the binding is writable
                    // (the check the store makes, which then folds into this
                    // one). If it isn't, exit here.
                    let b = self.binding(a, slot);
                    self.guard(
                        Opcode::CheckBinding(b, BindingCheck::Write),
                        vec![],
                        MType::Fact(mir::types::FactKind::Binding(b)),
                    );
                    let holder = match self.mm.bindings[b].lexical {
                        true => Opcode::GlobalLexicalEnv,
                        false => Opcode::GlobalObject,
                    };
                    let r = self.inst(holder, vec![], Some(MType::val(TagSet::OBJECT)));
                    self.push(r, Ty::Val(TagSet::OBJECT));
                    return Ok(());
                }
                let r = self.js(Opcode::JsBindGName(a), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            SetGName | StrictSetGName => {
                let index = p.next_uint32().unwrap();
                let a = self.atom(index)?;
                let v = self.pop();
                let env = self.pop();
                let (e, y) = (self.boxed(env), self.boxed(v));
                match self.s.syn_bids.get(&index) {
                    Some(&slot) if TYPED_GNAMES => {
                        // §3: `check.binding.write`, then a leaf store of
                        // the slot; a miss exits here.
                        let b = self.binding(a, slot);
                        let fact = self.guard(
                            Opcode::CheckBinding(b, BindingCheck::Write),
                            vec![],
                            MType::Fact(mir::types::FactKind::Binding(b)),
                        );
                        let (t, _) = self.f.add_inst(self.cur, Opcode::StoreGName(b), vec![fact, y], &[], vec![]);
                        self.f.witnesses[t] = Some(mir::func::Witness {
                            may_kill: mir::types::KillPattern::of(mir::ops::store_gname_kills(b, &self.mm)),
                        });
                    }
                    _ => self.js_void_keep(Opcode::JsSetName(a, op == StrictSetGName), vec![e, y], v),
                }
                self.repush(v);
            }
            TableSwitch => {
                let default_off = p.next_int32().unwrap();
                let low = p.next_int32().unwrap();
                let high = p.next_int32().unwrap();
                let first = p.next_uint24().unwrap() as usize;
                let x = self.pop();
                let n = usize::try_from((i64::from(high) - i64::from(low) + 1).max(0)).unwrap();
                let default = pc.branch(default_off);
                let mut targets = vec![];
                for k in 0..n {
                    let t = *self
                        .s
                        .script
                        .resume_offsets
                        .get(first + k)
                        .ok_or("TableSwitch resume index out of range")?;
                    targets.push(t);
                }
                // An int32, or a double that is exactly one, selects a case;
                // anything else takes the default.
                let i = match x.ty {
                    Ty::I32 => x.v,
                    Ty::F64 | Ty::Val(_) | Ty::Fn(_) => {
                        let f = match x.ty {
                            Ty::F64 => x.v,
                            _ => {
                                let d = self.new_block();
                                let o = self.f.add_param(d, MType::F64_TOP);
                                let Some(de) = self.edge_to(default, Some(pc)) else {
                                    self.term(Opcode::Unreachable, vec![], vec![]);
                                    return Ok(());
                                };
                                self.term(
                                    Opcode::GuardUnbox(UnboxKind::F64Num),
                                    vec![x.v],
                                    vec![
                                        Edge {
                                            block: d,
                                            args: vec![EdgeArg::Out(0)],
                                        },
                                        de,
                                    ],
                                );
                                self.at(d);
                                o
                            }
                        };
                        // -0 selects case 0 as +0 does: `x + 0` is +0 for
                        // either zero and `x` otherwise.
                        let z = self.const_f64(0.0);
                        let f = self.inst(
                            Opcode::F64Arith(F64Op::Add),
                            vec![f, z],
                            Some(MType::F64_TOP),
                        );
                        let d = self.new_block();
                        let o = self.f.add_param(d, MType::I32_TOP);
                        let Some(de) = self.edge_to(default, Some(pc)) else {
                            self.term(Opcode::Unreachable, vec![], vec![]);
                            return Ok(());
                        };
                        self.term(
                            Opcode::F64ToIntExact,
                            vec![f],
                            vec![
                                Edge {
                                    block: d,
                                    args: vec![EdgeArg::Out(0)],
                                },
                                de,
                            ],
                        );
                        self.at(d);
                        o
                    }
                    Ty::Bool | Ty::Obj(..) | Ty::ObjHint(_) | Ty::Ctor(..) | Ty::Native | Ty::Ta(_) | Ty::PrivateKey(_) => {
                        self.jump_to(default, Some(pc));
                        return Ok(());
                    }
                    Ty::Dead => unreachable!("a dead slot is never read"),
                };
                let lo = self.const_i32(low);
                let idx = self.inst(
                    Opcode::I32Wrap(ArithOp::Sub),
                    vec![i, lo],
                    Some(MType::I32_TOP),
                );
                let mut edges = vec![];
                for t in targets.into_iter().chain([default]) {
                    match self.edge_to(t, Some(pc)) {
                        Some(e) => edges.push(e),
                        None => {
                            self.term(Opcode::Unreachable, vec![], vec![]);
                            return Ok(());
                        }
                    }
                }
                self.term(Opcode::Switch(u32::try_from(n).unwrap()), vec![idx], edges);
            }
            Case => {
                // [lval, cond]: true pops both and jumps; false keeps lval.
                let off = p.next_int32().unwrap();
                let c = self.pop();
                let t = self.truthy(c);
                let (target, next) = (pc.branch(off), pc + op.len());
                let ne = self.edge_to(next, Some(pc));
                let lval = self.pop();
                let te = self.edge_to(target, Some(pc));
                self.st.push(lval);
                match (te, ne) {
                    (Some(te), Some(ne)) => self.term(Opcode::Br, vec![t], vec![te, ne]),
                    _ => self.term(Opcode::Unreachable, vec![], vec![]),
                }
            }
            Default => {
                let off = p.next_int32().unwrap();
                self.pop();
                self.jump_to(pc.branch(off), Some(pc));
            }
            StrictConstantEq | StrictConstantNe => {
                let operand = p.next_uint16().unwrap();
                let a = self.pop();
                // Against undefined or null: a tag test.
                let exact = match (operand >> 8) & 0xFF {
                    3 => Some(TagSet::prims(PRIM_UNDEFINED)),
                    4 => Some(TagSet::prims(PRIM_NULL)),
                    _ => None,
                };
                if exact.is_some_and(|t| self.fuse_test(a, t, op == StrictConstantNe)) {
                    return Ok(());
                }
                let small = i32::from((operand & 0xFF) as u8 as i8);
                let mut r = match a.ty {
                    // A number against an int8.
                    Ty::I32 if operand >> 8 < 2 => {
                        let c = self.const_i32(small);
                        self.inst(Opcode::Cmp(NumRepr::I32, Cc::Eq), vec![a.v, c], Some(MType::Bool))
                    }
                    Ty::F64 if operand >> 8 < 2 => {
                        let c = self.const_f64(f64::from(small));
                        self.inst(Opcode::Cmp(NumRepr::F64, Cc::Eq), vec![a.v, c], Some(MType::Bool))
                    }
                    _ => {
                        let x = self.boxed(a);
                        self.inst(Opcode::JsConstantStrictEq(operand), vec![x], Some(MType::Bool))
                    }
                };
                if op == StrictConstantNe {
                    r = self.not(r);
                }
                self.push(r, Ty::Bool);
            }
            IsNullOrUndefined => {
                // [v] -> [v, v is null or undefined], decided by the tags
                // when they say, else by a tag test merging both ways.
                let a = self.top();
                let nullish = TagSet::prims(PRIM_NULL | PRIM_UNDEFINED);
                let tags = a.ty.tags();
                let r = if tags.subset_of(nullish) {
                    self.inst(Opcode::ConstBool(true), vec![], Some(MType::Bool))
                } else if tags.intersect(nullish).is_empty() {
                    self.inst(Opcode::ConstBool(false), vec![], Some(MType::Bool))
                } else {
                    if self.fuse_test(a, nullish, false) {
                        return Ok(());
                    }
                    let x = self.boxed(a);
                    self.tag_test(x, nullish)
                };
                self.push(r, Ty::Bool);
            }
            TypeofEq => {
                let operand = p.next_uint8().unwrap();
                let a = self.pop();
                self.typeof_eq(a, operand);
            }

            // --- generic names, properties, elements and calls ---
            GetGName => {
                let index = p.next_uint32().unwrap();
                if self.s.next_is_typeof(pc, op) {
                    // `typeof name`: an unbound global reads as undefined.
                    let a = self.atom(index)?;
                    let r = self.js(Opcode::JsRt(RtOp::GetNameTypeof(a)), vec![], MType::VAL_TOP);
                    self.push(r, Ty::Val(TagSet::ALL));
                    return Ok(());
                }
                let a = self.atom(index)?;
                if let Some(&fg) = self.s.fused.get(&index) {
                    if self.fused_gname(a, fg) {
                        return Ok(());
                    }
                }
                let r = match self.s.syn_bids.get(&index) {
                    Some(&slot) if TYPED_GNAMES => {
                        let b = self.binding(a, slot);
                        if let Some(k) = self.mm.bindings[b].pred {
                            // A predicted function: while the binding's
                            // value fuse says it holds a compiled function
                            // of script `k`, the read is that function,
                            // typed (a call through it needs no callee
                            // guard); else exit here.
                            let fact = self.guard(
                                Opcode::CheckBinding(b, BindingCheck::Fn),
                                vec![],
                                MType::Fact(mir::types::FactKind::BindingFn(b)),
                            );
                            let t = MType::Val(mir::types::VSet::new(
                                TagSet::OBJECT,
                                mir::types::NumInfo::TOP,
                                ObjInfo::kind(ObjKind::Function(Some(k))),
                                mir::types::StrInfo::TOP,
                            ));
                            let r = self.inst(Opcode::LoadGName(b), vec![fact], Some(t));
                            self.gname_vals.insert(r, a);
                            self.push(r, Ty::Fn(k));
                            return Ok(());
                        }
                        // §3: `check.binding`, then a leaf load of the
                        // slot. A syntactic global is a non-configurable
                        // data property, so the check holds once resolved;
                        // a miss exits here.
                        let fact = self.guard(
                            Opcode::CheckBinding(b, BindingCheck::Read),
                            vec![],
                            MType::Fact(mir::types::FactKind::Binding(b)),
                        );
                        self.inst(Opcode::LoadGName(b), vec![fact], Some(MType::VAL_TOP))
                    }
                    _ => self.js(Opcode::JsGetName(a), vec![], MType::VAL_TOP),
                };
                self.gname_vals.insert(r, a);
                self.push(r, Ty::Val(TagSet::ALL));
                if let Some(&claim) = self.s.gname_types.get(&index) {
                    self.guard_result(claim, pc + op.len(), true);
                }
            }
            GetProp => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let recv = self.pop();
                let path = self.path_vals.get(&recv.v).cloned().map(|(root, mut names)| {
                    names.push(a);
                    (root, names)
                });
                if let Some((root, names)) = &path {
                    if let Some(cell) = self.path_cell(pc, names) {
                        let (join, value) = self.path_load(cell, *root, names);
                        let x = self.boxed(recv);
                        let v = self.data_get(a, x);
                        self.term(
                            Opcode::Jump,
                            vec![],
                            vec![Edge {
                                block: join,
                                args: vec![EdgeArg::Value(v)],
                            }],
                        );
                        self.push_path(pc, *root, names.clone(), join, value);
                        return Ok(());
                    }
                }
                self.get_prop_op(pc, pc + op.len(), a, recv)?;
                if let Some(path) = path.filter(|_| self.live && self.data_get_ok(a)) {
                    self.path_vals.insert(self.top().v, path);
                }
            }
            SetProp | StrictSetProp => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let v = self.pop();
                let recv = self.pop();
                self.set_prop_op(pc, pc + op.len(), a, recv, v, op == StrictSetProp);
            }
            GetElem if self.s.args_reads.as_ref().is_some_and(|r| r.contains(&pc)) => {
                // An element of the elided arguments object: an int32 index
                // within the actual count reads that actual; anything else
                // exits here, where the object is made (`exit_operands`)
                // and baseline reads it.
                let key = *self.st.last().unwrap();
                let ki = if key.ty == Ty::I32 {
                    key.v
                } else {
                    let b = self.boxed(key);
                    self.guard(Opcode::GuardUnbox(UnboxKind::I32), vec![b], MType::I32_TOP)
                };
                let n = self.elided_length();
                let zero = self.const_i32(0);
                let exit = self.exit_block(false);
                let nonneg = self.inst(Opcode::Cmp(NumRepr::I32, Cc::Ge), vec![ki, zero], Some(MType::Bool));
                let (b1, b2) = (self.new_block(), self.new_block());
                self.term(Opcode::Br, vec![nonneg], vec![Self::goto(b1), Self::goto(exit)]);
                self.at(b1);
                let below = self.inst(Opcode::Cmp(NumRepr::I32, Cc::Lt), vec![ki, n], Some(MType::Bool));
                self.term(Opcode::Br, vec![below], vec![Self::goto(b2), Self::goto(exit)]);
                self.at(b2);
                self.pop();
                self.pop();
                let ki = match self.s.elided_rest {
                    None | Some(0) => ki,
                    Some(first) => {
                        let first = self.const_i32(i32::try_from(first).unwrap());
                        self.inst(Opcode::I32Wrap(ArithOp::Add), vec![ki, first], Some(MType::I32_TOP))
                    }
                };
                let v = self.inst(Opcode::ActualArg, vec![ki], Some(MType::VAL_TOP));
                self.push(v, Ty::Val(TagSet::ALL));
            }
            GetElem if CONST_KEY_PROPS && self.st.last().and_then(|k| self.const_key_atom(*k)).is_some() => {
                // `o["name"]` (a key MIR knows is that string): `o.name`.
                let key = self.pop();
                let a = self.const_key_atom(key).unwrap();
                let recv = self.pop();
                self.get_prop_op(pc, pc + op.len(), a, recv)?;
            }
            GetElem => {
                self.ta_poly_site = TA_POLY && self.s.ctx.facts.elem_poly_sites.contains(&self.site(pc));
                let key = self.pop();
                let recv = self.pop();
                let ta = self.ta_elem(pc, recv, key);
                if let Some((o, i, k)) = ta.filter(|_| self.ta_read_is_number(pc, pc + op.len())) {
                    let r = self.load_ta_number(o, i, k, recv, key, pc + op.len());
                    self.st.push(r);
                    self.ta_poly_site = false;
                    return Ok(());
                }
                let r = if let Some((o, i, k)) = ta {
                    // The element inline, as a boxed number; out of
                    // bounds, the generic op (a fence unless it keeps, or
                    // a data read).
                    if !ELEM_DATA {
                        self.demote_for_generic_arm(1);
                    }
                    let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
                    let uint32 = k == crate::opsem::TaKind::Uint32;
                    let raw = match k {
                        _ if uint32 => MType::int_range(0, u32::MAX.into()),
                        _ if k.is_float() => MType::F64_TOP,
                        _ => MType::I32_TOP,
                    };
                    let p = self.f.add_param(ok, raw);
                    let jr = self.f.add_param(join, MType::VAL_TOP);
                    self.term(
                        Opcode::LoadTa,
                        vec![o, i],
                        vec![
                            Edge {
                                block: ok,
                                args: vec![EdgeArg::Out(0)],
                            },
                            Self::goto(generic),
                        ],
                    );
                    self.at(ok);
                    let p = if uint32 { self.inst(Opcode::IntToF64, vec![p], Some(MType::F64_TOP)) } else { p };
                    let ty = if k.is_float() || uint32 { Ty::F64 } else { Ty::I32 };
                    let b = self.boxed(Slot { v: p, ty });
                    let b = self.weaken(b, MType::VAL_TOP);
                    self.term(
                        Opcode::Jump,
                        vec![],
                        vec![Edge {
                            block: join,
                            args: vec![EdgeArg::Value(b)],
                        }],
                    );
                    self.at(generic);
                    let (x, kb) = (self.boxed(recv), self.boxed(key));
                    let r = self.get_elem(x, kb);
                    self.term(
                        Opcode::Jump,
                        vec![],
                        vec![Edge {
                            block: join,
                            args: vec![EdgeArg::Value(r)],
                        }],
                    );
                    self.at(join);
                    Some(jr)
                } else {
                    None
                };
                let r = if let Some(r) = r {
                    r
                } else {
                let known = self.in_read.get(&pc).copied();
                match self.native_elem(pc, recv, key).filter(|_| known.is_none()) {
                    // A self-hosted function may be called on `arguments` or a
                    // typed array, whose elements aren't dense.
                    Some((o, i))
                        if ELEM_LOAD_EXITS
                            && !self.ta_poly_site
                            && !self.s.self_hosted()
                            && !self.s.tested_elems.contains(&pc) =>
                    {
                        // A dense element inline; out of bounds or a
                        // hole, an exit (nothing has happened yet): no
                        // generic op rejoins, so what the code after it
                        // knows about memory survives it.
                        self.guard(Opcode::LoadElem, vec![o, i], MType::VAL_TOP)
                    }
                    Some((o, i)) => {
                        // A dense element inline; out of bounds or a
                        // hole, the generic op (a fence unless it keeps,
                        // or a data read).
                        if !ELEM_DATA {
                            self.demote_for_generic_arm(1);
                        }
                        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
                        let p = self.f.add_param(ok, MType::VAL_TOP);
                        let jr = self.f.add_param(join, MType::VAL_TOP);
                        self.term(
                            Opcode::LoadElem,
                            vec![o, i],
                            vec![
                                Edge {
                                    block: ok,
                                    args: vec![EdgeArg::Out(0)],
                                },
                                Self::goto(generic),
                            ],
                        );
                        self.at(ok);
                        self.term(
                            Opcode::Jump,
                            vec![],
                            vec![Edge {
                                block: join,
                                args: vec![EdgeArg::Value(p)],
                            }],
                        );
                        self.at(generic);
                        let (x, k) = (self.boxed(recv), self.boxed(key));
                        let r = self.get_elem(x, k);
                        self.term(
                            Opcode::Jump,
                            vec![],
                            vec![Edge {
                                block: join,
                                args: vec![EdgeArg::Value(r)],
                            }],
                        );
                        self.at(join);
                        jr
                    }
                    None => {
                        let (x, k) = (self.boxed(recv), self.boxed(key));
                        match known {
                            Some(e) => self.elem_or_get(e, x, k),
                            None => self.get_elem(x, k),
                        }
                    }
                }
                };
                self.ta_poly_site = false;
                self.push(r, Ty::Val(TagSet::ALL));
                let claim = if self.entry_end.is_some_and(|end| pc <= end) {
                    crate::facts::Claim::NONE
                } else {
                    let claim = self.s.ctx.facts.elem_sites.get(&self.site(pc)).copied().unwrap_or_default();
                    match ta {
                        // Known from the kind.
                        Some((_, _, k)) if claim.is_none() || claim.prims().subset_of(crate::opsem::NUM) => k.elem_claim(),
                        _ => claim,
                    }
                };
                if self.s.tested_elems.contains(&pc) {
                    self.guard_tested(claim, pc + op.len());
                } else {
                    self.guard_result(claim, pc + op.len(), true);
                }
            }
            SetElem | StrictSetElem
                if CONST_KEY_PROPS
                    && self.st.len() >= 2
                    && self.const_key_atom(self.st[self.st.len() - 2]).is_some() =>
            {
                // `o["name"] = v`: `o.name = v`.
                let v = self.pop();
                let key = self.pop();
                let a = self.const_key_atom(key).unwrap();
                let recv = self.pop();
                self.set_prop_op(pc, pc + op.len(), a, recv, v, op == StrictSetElem);
            }
            SetElem | StrictSetElem => {
                self.ta_poly_site = TA_POLY && self.s.ctx.facts.elem_poly_sites.contains(&self.site(pc));
                let v = self.pop();
                let key = self.pop();
                let recv = self.pop();
                // The value as the kind stores it, raw: an int32 for an
                // integer kind (Uint8Clamped clamps it), a number for a
                // float one. A value of unknown type is unboxed at run
                // time; a miss (or a
                // double into a Uint8Clamped array) takes the generic op.
                let clamped = |k| k == crate::opsem::TaKind::Uint8Clamped;
                let ta = self.ta_elem(pc, recv, key).and_then(|(o, i, k)| match (k.is_float(), v.ty.num()) {
                    (true, Some(_)) => Some((o, i, k, Some(self.as_f64(v)))),
                    (false, Some(Num::I32)) => Some((o, i, k, Some(self.as_i32(v)))),
                    (false, Some(Num::F64)) if !clamped(k) => Some((o, i, k, Some(self.to_int32(v)))),
                    (_, None) if !matches!(v.ty, Ty::Dead) => Some((o, i, k, None)),
                    _ => None,
                });
                if let Some((o, i, k, raw)) = ta {
                    let v = self.demote_value_for_generic_arm(v);
                    let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
                    let raw = match raw {
                        Some(r) => r,
                        None => {
                            let (kind, ty) = if k.is_float() {
                                (UnboxKind::F64Num, MType::F64_TOP)
                            } else if clamped(k) {
                                (UnboxKind::I32, MType::I32_TOP)
                            } else {
                                (UnboxKind::ToInt32, MType::I32_TOP)
                            };
                            let unboxed = self.new_block();
                            let r = self.f.add_param(unboxed, ty);
                            let y = self.boxed(v);
                            self.term(
                                Opcode::GuardUnbox(kind),
                                vec![y],
                                vec![
                                    Edge {
                                        block: unboxed,
                                        args: vec![EdgeArg::Out(0)],
                                    },
                                    Self::goto(generic),
                                ],
                            );
                            self.at(unboxed);
                            r
                        }
                    };
                    self.term(
                        Opcode::StoreTa,
                        vec![o, i, raw],
                        vec![Self::goto(ok), Self::goto(generic)],
                    );
                    self.at(ok);
                    self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                    self.at(generic);
                    let (x, kb, y) = (self.boxed(recv), self.boxed(key), self.boxed(v));
                    self.set_elem(op == StrictSetElem, x, kb, y, v);
                    self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                    self.at(join);
                    self.st.push(v);
                } else {
                match self.native_elem(pc, recv, key) {
                    Some((o, i)) if ELEM_STORE_EXITS && !self.ta_poly_site => {
                        // A dense overwrite or append inline (the lowering's
                        // append arm); a store it cannot do (growth, a hole
                        // past the prototypes' proof) exits before it.
                        let y = if v.ty == Ty::F64
                            && self
                                .s
                                .ctx
                                .facts
                                .elem_write_sites
                                .get(&self.site(pc))
                                .is_some_and(|m| m.prims().intersects(crate::opsem::PRIM_DOUBLE))
                        {
                            let t = MType::val(TagSet::DOUBLE);
                            self.inst(Opcode::BoxDouble, vec![v.v], Some(t))
                        } else {
                            self.boxed(v)
                        };
                        let ok = self.new_block();
                        let fail = self.exit_block(false);
                        self.term(Opcode::StoreElem(true), vec![o, i, y], vec![Self::goto(ok), Self::goto(fail)]);
                        self.at(ok);
                        self.st.push(v);
                    }
                    Some((o, i)) => {
                        // A dense overwrite inline; else the generic op.
                        let v = self.demote_value_for_generic_arm(v);
                        // A double under a write claim that admits Double
                        // goes in as the double it is: every
                        // read of the element admits the tag.
                        let y = if v.ty == Ty::F64
                            && self
                                .s
                                .ctx
                                .facts
                                .elem_write_sites
                                .get(&self.site(pc))
                                .is_some_and(|m| m.prims().intersects(crate::opsem::PRIM_DOUBLE))
                        {
                            let t = MType::val(TagSet::DOUBLE);
                            self.inst(Opcode::BoxDouble, vec![v.v], Some(t))
                        } else {
                            self.boxed(v)
                        };
                        let (ok, generic, join) = (self.new_block(), self.new_block(), self.new_block());
                        self.term(
                            Opcode::StoreElem(false),
                            vec![o, i, y],
                            vec![Self::goto(ok), Self::goto(generic)],
                        );
                        self.at(ok);
                        self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                        self.at(generic);
                        let (x, k) = (self.boxed(recv), self.boxed(key));
                        self.set_elem(op == StrictSetElem, x, k, y, v);
                        self.term(Opcode::Jump, vec![], vec![Self::goto(join)]);
                        self.at(join);
                        self.st.push(v);
                    }
                    None => {
                        let (x, k, y) = (self.boxed(recv), self.boxed(key), self.boxed(v));
                        self.set_elem(op == StrictSetElem, x, k, y, v);
                        self.repush(v);
                    }
                }
                }
            }
            // Generic operations through their runtime helpers.
            In if NATIVE_ELEMS
                && self.s.in_elems.contains_key(&pc)
                && self.st[self.st.len() - 1].ty == Ty::Native
                && self.st[self.st.len() - 2].ty.num() == Some(Num::I32) =>
            {
                let recv = self.pop();
                let key = self.pop();
                let r = self.in_elem(self.s.in_elems[&pc], key, recv);
                self.st.push(r);
            }
            Instanceof | In | HasOwn if RT_OPS => {
                let b = self.pop();
                let a = self.pop();
                let (x, y) = (self.boxed(a), self.boxed(b));
                let r = match op {
                    Instanceof => RtOp::Instanceof,
                    In => RtOp::In,
                    _ => RtOp::HasOwn,
                };
                let v = self.js(Opcode::JsRt(r), vec![x, y], MType::val(TagSet::BOOLEAN));
                self.push(v, Ty::Val(TagSet::BOOLEAN));
                if op == Instanceof {
                    self.narrow_instanceof(a);
                }
            }
            DelProp | StrictDelProp if RT_OPS => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let o = self.pop();
                let x = self.boxed(o);
                let r = RtOp::DelProp(a, op == StrictDelProp);
                let v = self.js(Opcode::JsRt(r), vec![x], MType::val(TagSet::BOOLEAN));
                self.push(v, Ty::Val(TagSet::BOOLEAN));
            }
            DelElem | StrictDelElem if RT_OPS => {
                let k = self.pop();
                let o = self.pop();
                let (x, y) = (self.boxed(o), self.boxed(k));
                let r = RtOp::DelElem(op == StrictDelElem);
                let v = self.js(Opcode::JsRt(r), vec![x, y], MType::val(TagSet::BOOLEAN));
                self.push(v, Ty::Val(TagSet::BOOLEAN));
            }
            NewInit | NewObject if RT_OPS => {
                let n = self.s.ctx.lit_nslots_in.get(&self.site(self.pc)).copied().unwrap_or(0);
                let lid = self.s.ctx.lit_stamps_in.get(&self.site(self.pc)).copied();
                // A stamped site's allocation is typed (`lit.new`, no
                // fence: MIR-MEMORY.md §4); another's, the generic op.
                let v = match lid {
                    Some(_) if LIT_OPS => self.js_static(Opcode::LitNew(n), vec![], MType::val(TagSet::OBJECT)),
                    _ => self.js(Opcode::JsRt(RtOp::NewObject(n)), vec![], MType::val(TagSet::OBJECT)),
                };
                // An object-literal stamp site: the layout idx with SLOTS
                // (the inits land at the row's slots by construction).
                if let Some(lid) = lid {
                    let w = (lid + 1) | crate::wasm::mir::abi::CLASS_WORD_SLOTS;
                    self.inst(Opcode::StampFresh(w), vec![v], None);
                    self.val_cls.insert(v, lid);
                    if LIT_OPS {
                        self.lit_rows.insert(v, lid);
                    }
                }
                self.push(v, Ty::Val(TagSet::OBJECT));
            }
            NewArray if RT_OPS => {
                let len = p.next_uint32().unwrap();
                let v = self.js(Opcode::JsRt(RtOp::NewArray(len)), vec![], MType::val(TagSet::OBJECT));
                self.push(v, Ty::Val(TagSet::OBJECT));
            }
            InitProp | InitHiddenProp | InitLockedProp if RT_OPS => {
                // [obj, v] -> [obj]
                use crate::wasm::mir::abi::{INIT_ATTR_ENUMERATE, INIT_ATTR_HIDDEN, INIT_ATTR_LOCKED};
                let a = self.atom(p.next_uint32().unwrap())?;
                let attrs = match op {
                    InitProp => INIT_ATTR_ENUMERATE,
                    InitHiddenProp => INIT_ATTR_HIDDEN,
                    _ => INIT_ATTR_LOCKED,
                };
                let v = self.pop();
                let o = self.top();
                // A field of the object that a constructor makes. An
                // assignment adds the same property, unless the prototype
                // chain has a setter or a read-only property of the name,
                // in which case `init_field` fails.
                if attrs == INIT_ATTR_ENUMERATE && self.ctor_add(pc + op.len(), a, o, v) {
                    return Ok(());
                }
                let (x, y) = (self.boxed(o), self.boxed(v));
                match self.lit_rows.get(&x) {
                    Some(&lid) if attrs == INIT_ATTR_ENUMERATE => {
                        let ok = self.new_block();
                        let err = self.exit_block(true);
                        let key = crate::ids::LayoutKey::new(lid);
                        self.term(Opcode::LitInit(a, key), vec![x, y], vec![Self::goto(ok), Self::goto(err)]);
                        self.at(ok);
                    }
                    _ => self.js_void(Opcode::JsRt(RtOp::InitProp(a, attrs)), vec![x, y]),
                }
            }
            InitElem | InitHiddenElem | InitLockedElem if RT_OPS => {
                // [obj, key, v] -> [obj]
                use crate::wasm::mir::abi::{INIT_ATTR_ENUMERATE, INIT_ATTR_HIDDEN, INIT_ATTR_LOCKED};
                let attrs = match op {
                    InitElem => INIT_ATTR_ENUMERATE,
                    InitHiddenElem => INIT_ATTR_HIDDEN,
                    _ => INIT_ATTR_LOCKED,
                };
                let v = self.pop();
                let k = self.pop();
                let o = self.top();
                if let (Ty::PrivateKey(a), INIT_ATTR_HIDDEN) = (k.ty, attrs) {
                    if !self.ctor_add(pc + op.len(), a, o, v) {
                        let (x, y) = (self.boxed(o), self.boxed(v));
                        self.js_void(Opcode::JsRt(RtOp::InitProp(a, attrs)), vec![x, y]);
                    }
                    return Ok(());
                }
                let (x, y, z) = (self.boxed(o), self.boxed(k), self.boxed(v));
                self.js_void(Opcode::JsRt(RtOp::InitElem(attrs)), vec![x, y, z]);
            }
            InitElemArray if RT_OPS => {
                // [obj, v] -> [obj]
                let index = p.next_uint32().unwrap();
                let v = self.pop();
                let o = self.top();
                let k = self.const_val(ConstVal::Int32(index as i32));
                let (x, z) = (self.boxed(o), self.boxed(v));
                let e = crate::wasm::mir::abi::INIT_ATTR_ENUMERATE;
                self.js_void(Opcode::JsRt(RtOp::InitElem(e)), vec![x, k, z]);
            }
            InitElemInc if RT_OPS => {
                // [obj, idx, v] -> [obj, idx + 1]: an array literal's
                // spread, its index an int32 (the literal's positions).
                let v = self.pop();
                let i = self.pop();
                if i.ty.num() != Some(Num::I32) {
                    return Err("InitElemInc index not int32".into());
                }
                let o = self.top();
                let (x, k, z) = (self.boxed(o), self.boxed(i), self.boxed(v));
                let e = crate::wasm::mir::abi::INIT_ATTR_ENUMERATE;
                self.js_void(Opcode::JsRt(RtOp::InitElem(e)), vec![x, k, z]);
                let iv = self.as_i32(i);
                let one = self.const_i32(1);
                let n = self.inst(Opcode::I32Wrap(ArithOp::Add), vec![iv, one], Some(MType::I32_TOP));
                self.push(n, Ty::I32);
            }
            ToPropertyKey if RT_OPS => {
                // An int32, a string or a symbol is its own key.
                let x = self.top();
                let keyish = TagSet::INT32.union(TagSet::STRING).union(TagSet::prims(crate::opsem::PRIM_SYMBOL));
                if !x.ty.tags().is_nonempty_subset_of(keyish) {
                    let x = self.pop();
                    let v = self.boxed(x);
                    let r = self.js(Opcode::JsRt(RtOp::ToPropertyKey), vec![v], MType::VAL_TOP);
                    self.push(r, Ty::Val(TagSet::ALL));
                }
            }
            Typeof | TypeofExpr if RT_OPS => {
                let a = self.pop();
                let x = self.boxed(a);
                let v = self.inst(Opcode::JsTypeof, vec![x], Some(MType::val(TagSet::STRING)));
                self.push(v, Ty::Val(TagSet::STRING));
            }
            Throw if RT_OPS => {
                let a = self.pop();
                let x = self.boxed(a);
                let err = self.exit_block(true);
                self.retain_locals(&Opcode::JsThrow);
                let (t, _) = self.f.add_inst(self.cur, Opcode::JsThrow, vec![x], &[], vec![Self::goto(err)]);
                self.live = false;
                self.f.witnesses[t] = Some(mir::func::Witness {
                    may_kill: mir::types::KillPattern::ALL,
                });
            }
            // The actuals (the frame's variable region is past them: the
            // lowering's `vp`).
            Arguments => {
                if self.s.apply_fwd.is_some() || self.s.args_reads.is_some() {
                    // Only forwarded (`apply_forward`): never made, unless an
                    // exit needs it (`exit_operands`). A value of its own,
                    // so no other undefined is mistaken for it.
                    let v = self.const_val(ConstVal::Undefined);
                    self.args_placeholder = Some(v);
                    self.push(v, Ty::Val(TagSet::prims(PRIM_UNDEFINED)));
                } else {
                    let v = self.js_static(Opcode::ArgsObject, vec![], MType::val(TagSet::OBJECT));
                    self.push(v, Ty::Val(TagSet::OBJECT));
                }
            }
            Rest => {
                let nformal = self.s.nargs.saturating_sub(1);
                if self.s.elided_rest.is_some() {
                    let v = self.const_val(ConstVal::Undefined);
                    self.args_placeholder = Some(v);
                    self.push(v, Ty::Val(TagSet::prims(PRIM_UNDEFINED)));
                    return Ok(());
                }
                let v = self.js_static(Opcode::RestArray(nformal), vec![], MType::val(TagSet::OBJECT));
                self.push(v, Ty::Val(TagSet::OBJECT));
            }
            ArgumentsLength => {
                let v = self.inst(Opcode::ArgsLength, vec![], Some(MType::I32_TOP));
                self.push(v, Ty::I32);
            }
            GetActualArg => {
                let i = self.pop();
                if i.ty != Ty::I32 {
                    return Err("GetActualArg of a non-int32 index".into());
                }
                let v = self.inst(Opcode::ActualArg, vec![i.v], Some(MType::VAL_TOP));
                self.push(v, Ty::Val(TagSet::ALL));
            }
            Iter => {
                // For-in (baseline's helpers): the property iterator; the
                // loop's names from it; its close. A throw inside exits,
                // and baseline's unwind closes it.
                let x = self.pop();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::Iter), vec![v], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            MoreIter => {
                let it = self.top();
                let v = self.boxed(it);
                let r = self.inst(Opcode::IterMore, vec![v], Some(MType::VAL_TOP));
                self.push(r, Ty::Val(TagSet::ALL));
            }
            IsNoIter => {
                let x = self.top();
                let v = self.boxed(x);
                let b = self.inst(Opcode::IterIsDone, vec![v], Some(MType::Bool));
                self.push(b, Ty::Bool);
            }
            EndIter => {
                self.pop();
                let it = self.pop();
                let v = self.boxed(it);
                self.inst(Opcode::IterEnd, vec![v], None);
            }
            Callee => {
                let v = self.inst(Opcode::FrameCallee, vec![], Some(MType::val(TagSet::OBJECT)));
                self.push(v, Ty::Val(TagSet::OBJECT));
            }
            CheckObjCoercible | CheckClassHeritage => {
                // The runtime's check of the value, which stays.
                let k = match op {
                    CheckObjCoercible => mir::ops::CHECK_OBJ_COERCIBLE,
                    _ => mir::ops::CHECK_CLASS_HERITAGE,
                };
                let x = self.top();
                let v = self.boxed(x);
                self.js_void(Opcode::JsRt(RtOp::Check(k)), vec![v]);
            }
            SetFunName => {
                let prefix = u32::from(p.next_uint8().unwrap());
                let name = self.pop();
                let fun = self.top();
                let (f, n) = (self.boxed(fun), self.boxed(name));
                self.js_void(Opcode::JsRt(RtOp::SetFunName(prefix)), vec![f, n]);
            }
            GlobalThis => {
                let r = self.js(Opcode::JsRt(RtOp::GlobalThis), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            BigInt => {
                let idx = p.next_uint32().unwrap();
                let r = self.js(Opcode::JsRt(RtOp::BigInt(idx)), vec![], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            MutateProto => {
                let proto = self.pop();
                let obj = self.top();
                let (o, pr) = (self.boxed(obj), self.boxed(proto));
                self.js_void(Opcode::JsRt(RtOp::MutateProto), vec![o, pr]);
            }
            CheckPrivateField => {
                let cond = u32::from(p.next_uint8().unwrap());
                let kind = u32::from(p.next_uint8().unwrap());
                let n = self.st.len();
                let (obj, key) = (self.st[n - 2], self.st[n - 1]);
                if let Ty::PrivateKey(a) = key.ty {
                    self.private_check_kind = kind;
                    if let Some(r) = self.private_check(pc, obj, a, cond) {
                        self.push(r, Ty::Bool);
                        return Ok(());
                    }
                }
                let obj = self.st[n - 2];
                let (o, k) = (self.boxed(obj), self.boxed(key));
                let r = self.js_static(Opcode::PrivateCheck(cond, kind), vec![o, k], MType::val(TagSet::BOOLEAN));
                self.push(r, Ty::Val(TagSet::BOOLEAN));
            }
            Hole => {
                let v = self.const_val(ConstVal::Hole);
                self.push(v, Ty::Val(TagSet::MAGIC));
            }
            // Always throws: baseline does, from here.
            ThrowMsg | ThrowSetConst => {
                let b = self.exit_block(false);
                self.term(Opcode::Jump, vec![], vec![Self::goto(b)]);
            }
            NewTarget => {
                // The frame's new.target (undefined unless constructed).
                let v = self.inst(Opcode::FrameNewTarget, vec![], Some(MType::VAL_TOP));
                self.push(v, Ty::Val(TagSet::ALL));
            }
            IsConstructing => {
                let v = self.const_val(ConstVal::IsConstructing);
                self.push(v, Ty::Val(TagSet::MAGIC));
            }
            New | NewContent => {
                // [callee, this, args…, new.target] -> [object]
                self.publish_this();
                let argc = usize::from(p.next_uint16().unwrap());
                let n = self.st.len();
                let operands: Vec<Slot> = self.st.drain(n - argc - 3..).collect();
                let vals: Vec<mir::Value> = operands.into_iter().map(|x| self.boxed(x)).collect();
                let site = self.site(pc);
                let mono = match self.s.ctx.facts.scripted_targets(site) {
                    [s] => Some(*s),
                    _ => None,
                };
                let nslots = crate::wasm::mir::stamp::construct_nslots(self.s.ctx, mono, site);
                let word = self.s.alloc_word(mono, site);
                self.argc = u32::try_from(argc).ok();
                self.new_target = mono.map(|script| SuperAlloc { script, nslots, word });
                let callee = match mono {
                    Some(k) if INLINE_CONSTRUCT => {
                        self.admit(&[k], true, false, &|s, k, ictx| s.callee(k, ictx)).map(|mut t| t.remove(0))
                    }
                    _ => None,
                };
                let r = match callee {
                    Some((k, c)) => self.inline_construct(k, &c, &vals, nslots, word),
                    _ => self.js(Opcode::Construct(nslots, word), vals, MType::val(TagSet::OBJECT)),
                };
                // The object the site's constructor builds: its layout, as
                // an advisory class (checked at use).
                let built = mono
                    .and_then(|f| self.s.ctx.stamp_ctors_in.get(&f))
                    .or_else(|| self.s.ctx.construct_sites_in.get(&site));
                if let Some(si) = built {
                    self.val_cls.insert(r, si.layout_id);
                }
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            PushLexicalEnv | PushClassBodyEnv | PushVarEnv => {
                // A scope's environment, made the frame's (write-through:
                // an exit's baseline frame, and its unwind, see it).
                let kind = match op {
                    PushLexicalEnv => mir::ops::ENV_LEXICAL,
                    PushClassBodyEnv => mir::ops::ENV_CLASS_BODY,
                    _ => mir::ops::ENV_VAR,
                };
                let e = self.js(Opcode::JsRt(RtOp::PushEnv(kind, pc.get())), vec![], MType::val(TagSet::OBJECT));
                self.inst(Opcode::EnvSet, vec![e], None);
            }
            EnterWith => {
                let x = self.pop();
                let v = self.boxed(x);
                let e = self.js(Opcode::JsRt(RtOp::EnterWith(pc.get())), vec![v], MType::val(TagSet::OBJECT));
                self.inst(Opcode::EnvSet, vec![e], None);
            }
            FreshenLexicalEnv | RecreateLexicalEnv => {
                let recreate = u32::from(op == RecreateLexicalEnv);
                let e = self.js(Opcode::JsRt(RtOp::FreshenEnv(recreate)), vec![], MType::val(TagSet::OBJECT));
                self.inst(Opcode::EnvSet, vec![e], None);
            }
            PopLexicalEnv | LeaveWith => {
                self.inst(Opcode::EnvPop, vec![], None);
            }
            GetName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let t = u32::from(self.s.next_is_typeof(pc, op));
                let r = self.js(Opcode::JsRt(RtOp::GetName(a, t)), vec![], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            BindName | BindUnqualifiedName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let k = u32::from(op == BindUnqualifiedName);
                let r = self.js(Opcode::JsRt(RtOp::BindName(a, k)), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            DelName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let r = self.js(Opcode::JsRt(RtOp::DelName(a)), vec![], MType::val(TagSet::BOOLEAN));
                self.push(r, Ty::Val(TagSet::BOOLEAN));
            }
            BindVar => {
                let r = self.js(Opcode::JsRt(RtOp::BindVar), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            SetName | StrictSetName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let v = self.pop();
                let env = self.pop();
                let (e, y) = (self.boxed(env), self.boxed(v));
                self.js_void(Opcode::JsRt(RtOp::SetName(a, op == StrictSetName)), vec![e, y]);
                self.repush(v);
            }
            Eval | StrictEval => {
                let argc = usize::from(p.next_uint16().unwrap());
                self.publish_this();
                let n = self.st.len();
                let operands: Vec<Slot> = self.st.drain(n - argc - 2..).collect();
                let vals: Vec<mir::Value> = operands.into_iter().map(|x| self.boxed(x)).collect();
                let r = self.js(Opcode::CallEval(pc.get()), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            Coalesce => {
                // `a ?? b`: on to `b` when the top is null or undefined,
                // else keep it and jump past.
                let off = p.next_int32().unwrap();
                let a = self.top();
                let nullish = TagSet::prims(PRIM_NULL | PRIM_UNDEFINED);
                let tags = a.ty.tags();
                let b = if tags.subset_of(nullish) {
                    self.inst(Opcode::ConstBool(true), vec![], Some(MType::Bool))
                } else if tags.intersect(nullish).is_empty() {
                    self.inst(Opcode::ConstBool(false), vec![], Some(MType::Bool))
                } else {
                    let x = self.boxed(a);
                    self.tag_test(x, nullish)
                };
                let (target, next) = (pc.branch(off), pc + op.len());
                self.branch(b, next, target);
            }
            Object | CallSiteObj => {
                let index = p.next_uint32().unwrap();
                let r = self.inst(Opcode::ObjectLit(index), vec![], Some(MType::val(TagSet::OBJECT)));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            EnvCallee => {
                let hops = match op.len() {
                    2 => u32::from(p.next_uint8().unwrap()),
                    _ => u32::from(p.next_uint16().unwrap()),
                };
                let r = self.inst(Opcode::EnvCallee(hops), vec![], Some(MType::val(TagSet::OBJECT)));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            InitElemGetter | InitHiddenElemGetter | InitElemSetter | InitHiddenElemSetter => {
                let kind = u32::from(matches!(op, InitElemSetter | InitHiddenElemSetter))
                    | (u32::from(matches!(op, InitHiddenElemGetter | InitHiddenElemSetter)) << 1);
                let f = self.pop();
                let k = self.pop();
                let o = self.top();
                let (x, y, z) = (self.boxed(o), self.boxed(k), self.boxed(f));
                self.js_void(Opcode::JsRt(RtOp::InitElemGetSet(kind)), vec![x, y, z]);
            }
            SuperCall => {
                let argc = usize::from(p.next_uint16().unwrap());
                self.super_call(argc);
            }
            SuperBase | SuperFun => {
                let x = self.pop();
                let v = self.boxed(x);
                let r = if op == SuperBase { Opcode::SuperBase } else { Opcode::SuperFun };
                let tags = TagSet::OBJECT.union(TagSet::prims(PRIM_NULL));
                let r = self.inst(r, vec![v], Some(MType::val(tags)));
                self.push(r, Ty::Val(tags));
            }
            GetPropSuper => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let base = self.pop();
                let recv = self.pop();
                let (x, y) = (self.boxed(recv), self.boxed(base));
                // Only a getter uses the receiver, and a data read exits for one.
                let r = if self.data_get_ok(a) {
                    self.data_get_op(Opcode::GetBaseData(a), y)
                } else if let Some(target) = self.accessor_site(pc, a, false) {
                    let op = Opcode::JsRt(RtOp::GetPropSuper(a));
                    self.accessor_call(a, None, target, recv, Some(y), vec![x], MType::VAL_TOP, Some(op))
                } else {
                    self.js(Opcode::JsRt(RtOp::GetPropSuper(a)), vec![x, y], MType::VAL_TOP)
                };
                self.push(r, Ty::Val(TagSet::ALL));
                let claim = self.s.ctx.facts.field_sites.get(&self.site(pc)).copied();
                self.guard_result(claim.unwrap_or_default(), pc + op.len(), false);
            }
            GetElemSuper => {
                let base = self.pop();
                let key = self.pop();
                let recv = self.pop();
                let vals = vec![self.boxed(recv), self.boxed(key), self.boxed(base)];
                let r = self.js(Opcode::JsRt(RtOp::GetElemSuper), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            SetPropSuper | StrictSetPropSuper => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let v = self.pop();
                let base = self.pop();
                let recv = self.pop();
                let vals = vec![self.boxed(recv), self.boxed(base), self.boxed(v)];
                let r = self.js(Opcode::JsRt(RtOp::SetPropSuper(a, op == StrictSetPropSuper)), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            SetElemSuper | StrictSetElemSuper => {
                let v = self.pop();
                let base = self.pop();
                let key = self.pop();
                let recv = self.pop();
                let vals = vec![self.boxed(recv), self.boxed(key), self.boxed(base), self.boxed(v)];
                let r = self.js(Opcode::JsRt(RtOp::SetElemSuper(op == StrictSetElemSuper)), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            InitHomeObject => {
                let home = self.pop();
                let f = self.top();
                let (x, y) = (self.boxed(f), self.boxed(home));
                self.js_void(Opcode::JsRt(RtOp::InitHomeObject), vec![x, y]);
            }
            FunWithProto => {
                let index = p.next_uint32().unwrap();
                let x = self.pop();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::FunWithProto(index)), vec![v], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            CheckThisReinit => {
                // `this` must still be the TDZ sentinel: baseline throws if
                // `super` was called before.
                let x = self.top();
                if x.ty.tags() != TagSet::MAGIC {
                    let v = self.boxed(x);
                    self.guard(Opcode::GuardTags(TagSet::MAGIC), vec![v], MType::val(TagSet::MAGIC));
                }
            }
            CheckReturn => {
                // [this] -> [result], with the frame's rval.
                let t = self.pop();
                let rv = self.st[self.rval_ix()];
                // Without a `return`, the result is an initialized `this`.
                if rv.ty.tags() == TagSet::prims(PRIM_UNDEFINED) && !t.ty.tags().magic {
                    self.repush(t);
                    return Ok(());
                }
                let (x, y) = (self.boxed(t), self.boxed(rv));
                let r = self.js(Opcode::JsRt(RtOp::CheckReturn), vec![x, y], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            AddDisposable => {
                let hint = u32::from(p.next_uint8().unwrap());
                let nc = self.pop();
                let m = self.pop();
                let v = self.pop();
                let vals = vec![self.boxed(v), self.boxed(m), self.boxed(nc)];
                self.js_void(Opcode::JsRt(RtOp::AddDisposable(hint)), vals);
            }
            TakeDisposeCapability => {
                let r = self.js(Opcode::JsRt(RtOp::TakeDisposeCapability), vec![], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            CreateSuppressedError => {
                let sup = self.pop();
                let e = self.pop();
                let vals = vec![self.boxed(e), self.boxed(sup)];
                let r = self.js(Opcode::JsRt(RtOp::CreateSuppressedError), vals, MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            GetBoundName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let x = self.pop();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::GetBoundName(a)), vec![v], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            ObjWithProto => {
                let x = self.pop();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::ObjWithProto), vec![v], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            NewPrivateName => {
                let a = self.atom(p.next_uint32().unwrap())?;
                let t = TagSet::prims(crate::opsem::PRIM_SYMBOL);
                let r = self.js(Opcode::JsRt(RtOp::NewPrivateName(a)), vec![], MType::val(t));
                self.push(r, Ty::Val(t));
            }
            DynamicImport => {
                let phase = p.next_import_phase().ok_or("dynamic import: missing phase")?;
                let o = self.pop();
                let s = self.pop();
                let vals = vec![self.boxed(s), self.boxed(o)];
                let op = Opcode::JsRt(RtOp::DynamicImport(u32::from(phase)));
                let r = self.js(op, vals, MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            SpreadEval | StrictSpreadEval => {
                self.publish_this();
                let arr = self.pop();
                let thisv = self.pop();
                let callee = self.pop();
                let vals = vec![self.boxed(callee), self.boxed(thisv), self.boxed(arr)];
                let r = self.js(Opcode::JsRt(RtOp::SpreadEval(pc.get())), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            Generator => {
                let r = self.js(Opcode::JsRt(RtOp::CreateGenerator), vec![], MType::val(TagSet::OBJECT));
                self.push(r, Ty::Val(TagSet::OBJECT));
            }
            InitialYield | Yield | Await => {
                // Suspend with the frame as an exit writes it; a resume
                // enters this yield's own root at the landing (§5.2's
                // onramps, keyed by the resume index).
                let index = p.next_uint24().unwrap();
                let initial = op == InitialYield;
                let before = self.st.clone();
                let ops = self.exit_operands(pc, &before);
                let (nargs, nlocals) = (self.s.nargs, self.s.nlocals);
                self.term(
                    Opcode::GenSuspend {
                        pc,
                        index,
                        nargs,
                        nlocals,
                        initial,
                    },
                    ops,
                    vec![],
                );
                let popped = if initial { 1 } else { 2 };
                self.resume_root(index, pc + op.len(), &before, popped)?;
            }
            AfterYield => {
                p.next_uint24();
            }
            FinalYieldRval => {
                let g = self.pop();
                let gv = self.boxed(g);
                self.js_void(Opcode::JsRt(RtOp::GenFinal), vec![gv]);
                let x = self.st[self.rval_ix()];
                let v = if x.ty == Ty::Dead {
                    self.const_val(ConstVal::Undefined)
                } else {
                    self.boxed(x)
                };
                self.term(Opcode::Return, vec![v], vec![]);
            }
            ResumeKind => {
                let kind = i32::from(p.next_uint8().unwrap());
                let v = self.const_i32(kind);
                self.push(v, Ty::I32);
            }
            IsGenClosing => {
                let x = self.top();
                let v = self.boxed(x);
                let b = self.inst(Opcode::IsGenClosing, vec![v], Some(MType::Bool));
                self.push(b, Ty::Bool);
            }
            CheckResumeKind => {
                // [val, gen, kind] -> [val]: next goes on; throw and return
                // raise through the helper, which always fails.
                let k = self.pop();
                let g = self.pop();
                let next = match k.ty {
                    Ty::I32 => self.const_i32_of(k.v),
                    _ => None,
                };
                if next != Some(0) {
                    let ki = if k.ty == Ty::I32 {
                        k.v
                    } else {
                        let kv = self.boxed(k);
                        self.guard(Opcode::GuardUnbox(UnboxKind::I32), vec![kv], MType::I32_TOP)
                    };
                    let zero = self.const_i32(0);
                    let is_next = self.inst(Opcode::Cmp(NumRepr::I32, Cc::Eq), vec![ki, zero], Some(MType::Bool));
                    let (cont, raise) = (self.new_block(), self.new_block());
                    self.term(Opcode::Br, vec![is_next], vec![Self::goto(cont), Self::goto(raise)]);
                    let saved = (self.st.clone(), self.pre.clone(), self.renames.len());
                    self.at(raise);
                    let v = self.top();
                    let vals = vec![self.boxed(v), self.boxed(g), self.boxed(k)];
                    // A return stages its value as the frame's rval: the
                    // throw's exit must leave that slot as the helper wrote
                    // it.
                    let ix = self.rval_ix();
                    self.pre[ix] = Slot::dead();
                    self.js_void(Opcode::JsRt(RtOp::GenCheckResume), vals);
                    self.term(Opcode::Unreachable, vec![], vec![]);
                    // The slots weakened for the helper are defined in
                    // `raise`, which doesn't dominate `cont`.
                    self.st = saved.0;
                    self.pre = saved.1;
                    self.renames.truncate(saved.2);
                    (self.exit_blk, self.throw_blk) = (None, None);
                    self.at(cont);
                }
            }
            AsyncAwait | AsyncResolve => {
                let g = self.pop();
                let v = self.pop();
                let vals = vec![self.boxed(v), self.boxed(g)];
                let r = self.js(Opcode::JsRt(RtOp::AsyncAwait(u32::from(op == AsyncResolve))), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            AsyncReject => {
                let g = self.pop();
                let stack = self.pop();
                let reason = self.pop();
                let vals = vec![self.boxed(reason), self.boxed(stack), self.boxed(g)];
                let r = self.js(Opcode::JsRt(RtOp::AsyncReject), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            CanSkipAwait => {
                let x = self.top();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::CanSkipAwait), vec![v], MType::val(TagSet::BOOLEAN));
                self.push(r, Ty::Val(TagSet::BOOLEAN));
            }
            MaybeExtractAwaitValue => {
                // [v, can] -> [v', can]
                let can = self.pop();
                let x = self.pop();
                let vals = vec![self.boxed(x), self.boxed(can)];
                let r = self.js(Opcode::JsRt(RtOp::MaybeExtractAwait), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
                self.repush(can);
            }
            Resume => {
                let k = self.pop();
                let v = self.pop();
                let g = self.pop();
                let vals = vec![self.boxed(g), self.boxed(v), self.boxed(k)];
                let r = self.js(Opcode::JsRt(RtOp::Resume), vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            CallIter | CallContentIter => {
                // An iterator method (`obj[Symbol.iterator]()`, a
                // `return`): the ordinary call, whose uncallable callee
                // throws the iterator protocol's error.
                let argc = usize::from(p.next_uint16().unwrap());
                self.publish_this();
                let n = self.st.len();
                let operands: Vec<Slot> = self.st.drain(n - argc - 2..).collect();
                let vals: Vec<mir::Value> = operands.into_iter().map(|x| self.boxed(x)).collect();
                let r = self.js(Opcode::CallIter, vals, MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
                let claim = self.s.ctx.facts.call_types.get(&self.site(pc)).copied();
                self.guard_result(claim.unwrap_or_default(), pc + op.len(), false);
            }
            SpreadSuperCall if self.s.elided_rest.is_some() && self.s.args_reads.as_ref().is_some_and(|r| r.contains(&pc)) => {
                // `super(...rest)`: the arguments that this constructor got.
                let (first, argc) = (self.s.elided_rest.unwrap(), self.s.ictx.argc.unwrap());
                let nt = self.pop();
                self.pop();
                let actuals: Vec<mir::Value> = (first..argc)
                    .map(|k| self.inst(Opcode::ActualArgOr(k), vec![], Some(MType::VAL_TOP)))
                    .collect();
                for v in actuals {
                    self.push(v, Ty::Val(TagSet::ALL));
                }
                self.st.push(nt);
                self.super_call((argc.saturating_sub(first)) as usize);
            }
            SpreadCall | SpreadNew | SpreadSuperCall => {
                // `f(...a)` / `new f(...a)` / `super(...a)`: baseline's
                // helper, over the spread's argument array.
                let construct = op != SpreadCall;
                self.publish_this();
                let nt = if construct {
                    let x = self.pop();
                    self.boxed(x)
                } else {
                    self.const_val(ConstVal::Null)
                };
                let arr = self.pop();
                let thisv = self.pop();
                let callee = self.pop();
                let vals = vec![self.boxed(callee), self.boxed(thisv), self.boxed(arr), nt];
                let (out, ty) = if construct {
                    (MType::val(TagSet::OBJECT), TagSet::OBJECT)
                } else {
                    (MType::VAL_TOP, TagSet::ALL)
                };
                let r = self.js(Opcode::JsRt(RtOp::SpreadCall(u32::from(construct))), vals, out);
                self.push(r, Ty::Val(ty));
            }
            OptimizeSpreadCall => {
                let x = self.pop();
                let v = self.boxed(x);
                let r = self.js(Opcode::JsRt(RtOp::OptimizeSpreadCall), vec![v], MType::VAL_TOP);
                self.push(r, Ty::Val(TagSet::ALL));
            }
            OptimizeGetIterator => {
                let x = self.pop();
                let v = self.boxed(x);
                let b = self.inst(Opcode::IterOptimizable, vec![v], Some(MType::Bool));
                self.push(b, Ty::Bool);
            }
            CheckIsObj => {
                let kind = u32::from(p.next_uint8().unwrap());
                let x = self.top();
                let v = self.boxed(x);
                self.js_void(Opcode::JsRt(RtOp::CheckIsObj(kind)), vec![v]);
            }
            CloseIter => {
                let kind = u32::from(p.next_uint8().unwrap());
                let x = self.pop();
                let v = self.boxed(x);
                self.js_void(Opcode::JsRt(RtOp::CloseIter(kind)), vec![v]);
            }
            Call | CallIgnoresRv | CallContent => {
                let argc = usize::from(p.next_uint16().unwrap());
                if self.math_call(argc) {
                    return Ok(());
                }
                if self.intrinsic_call(argc) {
                    return Ok(());
                }
                if let Some(&end) = self.s.iter_steps.get(&pc) {
                    let done = self.s.iter_dones.get(&pc).copied();
                    self.iter_step(done, |r, v| {
                        if let Some(v) = v {
                            r.push(v, Ty::Val(TagSet::ALL));
                            r.jump_to(end, Some(pc));
                        } else {
                            // In place of the result object, which is popped.
                            r.push_undefined();
                            r.jump_to(done.unwrap(), Some(pc));
                        }
                    });
                }
                if let Some(&layout::DestructuringStep { end, refs }) = self.s.destructuring_steps.get(&pc) {
                    self.iter_step(Some(end), |r, v| {
                        let done = r.inst(Opcode::ConstBool(v.is_none()), vec![], Some(MType::Bool));
                        let at = r.st.len() - refs;
                        r.st.insert(at, Slot { v: done, ty: Ty::Bool });
                        match v {
                            Some(v) => r.push(v, Ty::Val(TagSet::ALL)),
                            None => r.push_undefined(),
                        }
                        r.jump_to(end, Some(pc));
                    });
                }
                // After a field initializer, the object has the fields
                // before this one: guarded, so there is nothing to publish.
                let init = self.s.ctx.facts.init_calls.contains_key(&self.site(pc));
                let n = self.st.len();
                if !init || self.ctor_reguard(self.st[n - argc - 1]).is_none() {
                    self.publish_this();
                }
                let mut operands: Vec<Slot> = self.st.drain(n - argc - 2..).collect();
                // A receiver (or a `.call`'s `this`) a fence demoted from
                // under construction, for callees to inline: back to its
                // construction state (§2.3).
                {
                    let site = self.site(pc);
                    let facts = &self.s.ctx.facts;
                    let direct = !facts.scripted_targets(site).is_empty();
                    let fwd = (argc >= 1
                        && facts.apply_sites.get(&site) == Some(&crate::facts::CallForm::Call)
                        && (facts.apply_targets.contains_key(&site) || facts.apply_target_sets.contains_key(&site)))
                        || (argc == 2 && self.s.apply_fwd.as_ref().is_some_and(|f| f.contains(&pc)));
                    for (i, want) in [(1, direct), (2, fwd)] {
                        if want {
                            if let Some(s) = self.ctor_reguard(operands[i]) {
                                operands[i] = s;
                            }
                        }
                    }
                }
                // A known closure is the callee (context-sensitive: known
                // here, maybe not where the analysis looked); the closures
                // the call passes go to the callee's build.
                let known = match operands[0].ty {
                    Ty::Fn(k) => Some(k),
                    _ => None,
                };
                let fns: Vec<Option<ScriptId>> = operands[2..]
                    .iter()
                    .map(|x| match x.ty {
                        Ty::Fn(k) => Some(k),
                        _ => None,
                    })
                    .collect();
                // An object under construction as the receiver, or as a
                // `.call`'s `this`: callees built for it (§2.3).
                let this_ctor = |x: Option<&Slot>| match x.map(|x| x.ty) {
                    Some(Ty::Ctor(k, n, t)) => Some((k, n, t)),
                    _ => None,
                };
                let recv_ctor = this_ctor(operands.get(1)).map(|c| (c, operands[1]));
                let fwd_ctor = this_ctor(operands.get(2)).map(|c| (c, operands[2]));
                // A published receiver of a proven type: callees built for
                // it, its own guard subsumed.
                let recv_obj = match operands.get(1).map(|x| x.ty) {
                    Some(Ty::Obj(keys, t, sl)) if TYPED_THIS && recv_ctor.is_none() => {
                        Some(((keys.lo.get(), keys.hi.get(), t, sl), operands[1].v))
                    }
                    _ => None,
                };
                let vals: Vec<mir::Value> = operands.into_iter().map(|x| self.boxed(x)).collect();
                let facts_sids = self.s.ctx.facts.scripted_targets(self.site(pc));
                let known_sids: Vec<ScriptId> = known.into_iter().collect();
                let sids: &[ScriptId] = if known.is_some() { &known_sids } else { facts_sids };
                let mut sids: Vec<ScriptId> = sids.to_vec();
                // A callee that the analysis doesn't know, passed a closure.
                let builtin = self
                    .array_builtin(vals[0])
                    .filter(|_| sids.is_empty() && fns.iter().any(Option::is_some));
                sids.extend(builtin);
                let forward = if argc == 2 && self.hasown_site() {
                    Some(self.hasown_call(&vals))
                } else if argc >= 1 {
                    self.call_forward(&vals, &fns[1..], fwd_ctor.map(|(c, x)| (c, x, vals[2])))
                } else {
                    None
                };
                let r = if let Some(r) = forward {
                    r
                } else if argc == 2 && self.s.apply_fwd.as_ref().is_some_and(|f| f.contains(&pc)) {
                    self.apply_forward(&vals, fwd_ctor)
                } else if let Some(targets) = {
                    self.argc = u32::try_from(argc).ok();
                    let rc = recv_ctor.map(|(c, _)| c);
                    let ro = recv_obj.map(|(o, _)| o);
                    let fns = &fns;
                    self.admit(&sids, false, builtin.is_some(), &|s, k, ictx| s.callee_ctx(k, fns, rc, ro, ictx))
                } {
                    let raw = recv_ctor.map(|(_, x)| self.ctor_pass(x, vals[1]));
                    let r = if let Some((_, o)) = recv_obj {
                        self.inline_call_this(&targets, &vals, None, Some(o), false)
                    } else {
                        self.inline_call_this(&targets, &vals, None, raw, raw.is_some())
                    };
                    if raw.is_some() {
                        self.ctor_after(&targets, vals[1]);
                    }
                    r
                } else {
                    // Not inlined: a known single callee is called
                    // directly while it is the callee.
                    self.likely_targets = if DIRECT_CALLS
                        && sids.len() <= MAX_DIRECT_TARGETS
                        && sids.iter().all(|&k| self.s.direct_ok(k))
                    {
                        sids.to_vec()
                    } else {
                        vec![]
                    };
                    self.result_unused = op == CallIgnoresRv;
                    let r = self.js(Opcode::Call, vals, MType::VAL_TOP);
                    self.result_unused = false;
                    self.likely_targets.clear();
                    if let Some(((key, n, t), x)) = recv_ctor {
                        if let Some(i) = self.initializer_field(key) {
                            let v = self.renamed(x).v;
                            self.ctor_hint.insert(v, (key, n.with(i), t));
                        }
                    }
                    r
                };
                self.push(r, Ty::Val(TagSet::ALL));
                if op != CallIgnoresRv {
                    let claim = self.s.ctx.facts.call_types.get(&self.site(pc)).copied();
                    self.guard_result(claim.unwrap_or_default(), pc + op.len(), false);
                }
            }

            op => return Err(format!("{op:?}")),
        }
        Ok(())
    }

    /// `a - b`, `a * b` or `a / b`, where one operand is a double and the
    /// other is not known to be a number: the double op if it is one, else the
    /// primitive op. The result is a number in both cases, since a double
    /// operand rules out a BigInt result. Returns false, without building
    /// anything, for other operands.
    fn f64_or_prim(&mut self, op: F64Op, k: JsBinop, a: Slot, b: Slot) -> bool {
        let other = match (a.ty, b.ty) {
            (Ty::F64, Ty::Val(t)) if !t.intersect(TagSet::NUMBER).is_empty() => b,
            (Ty::Val(t), Ty::F64) if !t.intersect(TagSet::NUMBER).is_empty() => a,
            _ => return false,
        };
        let js = Opcode::JsBinop(k);
        if !PRIM_OPS || mir::ops::PrimOp::of(&js).is_none() {
            return false;
        }
        let (num, slow, join) = (self.new_block(), self.new_block(), self.new_block());
        let u = self.f.add_param(num, MType::F64_TOP);
        let r = self.f.add_param(join, MType::F64_TOP);
        let to = |block, v| Edge {
            block,
            args: vec![v],
        };
        self.term(
            Opcode::GuardUnbox(UnboxKind::F64Num),
            vec![other.v],
            vec![to(num, EdgeArg::Out(0)), Self::goto(slow)],
        );
        self.at(num);
        let (x, y) = if a.ty == Ty::F64 { (a.v, u) } else { (u, b.v) };
        let v = self.inst(Opcode::F64Arith(op), vec![x, y], Some(MType::F64_TOP));
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(v))]);
        self.at(slow);
        let (x, y) = (self.boxed_any_num(a), self.boxed_any_num(b));
        let v = self.prim_or_js(js, vec![x, y], MType::val(TagSet::NUMBER));
        let v = self.inst(Opcode::Unbox(UnboxKind::F64Num), vec![v], Some(MType::F64_TOP));
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(v))]);
        self.at(join);
        self.push(r, Ty::F64);
        true
    }

    /// Whether `>>>` by `count` always gives an int32: by a constant other than 0,
    /// after the count is masked to five bits.
    fn shifts_to_int32(&self, count: Slot) -> bool {
        matches!(self.f.ty(count.v), MType::I32(r) if r.lo == r.hi && r.lo & 31 != 0)
    }

    /// `x >>> y`, as an int32 if it always is one (`small`), else as a double.
    fn ushr(&mut self, x: mir::Value, y: mir::Value, small: bool) -> Slot {
        let r = self.inst(Opcode::I32Ushr, vec![x, y], Some(MType::int_range(0, u32::MAX.into())));
        if small {
            Slot { v: self.inst(Opcode::ToInt32, vec![r], Some(MType::I32_TOP)), ty: Ty::I32 }
        } else {
            Slot { v: self.inst(Opcode::IntToF64, vec![r], Some(MType::F64_TOP)), ty: Ty::F64 }
        }
    }

    /// Bit operation or shift `op`, where one operand is a number and the other is
    /// not known to be one: on int32s if it is, else the primitive op `k`. The
    /// result is an int32, or a number for `>>>`, since the first operand rules out
    /// a BigInt. Returns false, without building anything, for other operands.
    fn bits_or_prim(&mut self, op: Opcode, k: JsBinop, a: Slot, b: Slot) -> bool {
        let other = match (a.ty.num(), b.ty.num()) {
            (Some(_), None) => b,
            (None, Some(_)) => a,
            _ => return false,
        };
        let number = matches!(other.ty, Ty::Val(t) if !t.intersect(TagSet::NUMBER).is_empty());
        let js = Opcode::JsBinop(k);
        if !number || !PRIM_OPS || mir::ops::PrimOp::of(&js).is_none() {
            return false;
        }
        let ushr = op == Opcode::I32Ushr;
        let small = !ushr || self.shifts_to_int32(b);
        let (ty, mty) = if small { (Ty::I32, MType::I32_TOP) } else { (Ty::F64, MType::F64_TOP) };
        let (num, slow, join) = (self.new_block(), self.new_block(), self.new_block());
        let u = self.f.add_param(num, MType::I32_TOP);
        let r = self.f.add_param(join, mty);
        let to = |block, v| Edge { block, args: vec![v] };
        self.term(
            Opcode::GuardUnbox(UnboxKind::ToInt32),
            vec![other.v],
            vec![to(num, EdgeArg::Out(0)), Self::goto(slow)],
        );
        self.at(num);
        let (x, y) = if a.ty.num().is_some() { (self.to_int32(a), u) } else { (u, self.to_int32(b)) };
        let v = if ushr {
            self.ushr(x, y, small).v
        } else {
            let t = self.sig_result(&op, &[x, y]);
            self.inst(op, vec![x, y], Some(t))
        };
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(v))]);
        self.at(slow);
        let (x, y) = (self.boxed_any_num(a), self.boxed_any_num(b));
        let tags = if ushr { TagSet::NUMBER } else { TagSet::INT32 };
        let v = self.prim_or_js(js, vec![x, y], MType::val(tags));
        let kind = match (ushr, small) {
            (false, _) => UnboxKind::I32,
            (true, true) => UnboxKind::ToInt32,
            (true, false) => UnboxKind::F64Num,
        };
        let v = self.inst(Opcode::Unbox(kind), vec![v], Some(mty));
        self.term(Opcode::Jump, vec![], vec![to(join, EdgeArg::Value(v))]);
        self.at(join);
        self.push(r, ty);
        true
    }

    fn js_binop(&mut self, k: JsBinop, a: Slot, b: Slot) {
        let (x, y) = (self.boxed_any_num(a), self.boxed_any_num(b));
        // A BigInt result needs both operands BigInt after ToNumeric; an
        // operand that is no BigInt and no object (whose valueOf might
        // give one) makes it a Number, or a TypeError for mixing.
        let big_free = |s: Slot| {
            s.ty
                .tags()
                .intersect(TagSet::prims(PRIM_BIGINT).union(TagSet::OBJECT))
                .is_empty()
        };
        let no_big = big_free(a) || big_free(b);
        let tags = match k {
            JsBinop::Ursh => TagSet::NUMBER,
            JsBinop::BitAnd | JsBinop::BitOr | JsBinop::BitXor | JsBinop::Lsh | JsBinop::Rsh if no_big => {
                TagSet::INT32
            }
            JsBinop::BitAnd | JsBinop::BitOr | JsBinop::BitXor | JsBinop::Lsh | JsBinop::Rsh => {
                TagSet::prims(PRIM_INT32 | PRIM_BIGINT)
            }
            _ if no_big => TagSet::NUMBER,
            _ => TagSet::prims(crate::opsem::NUM | PRIM_BIGINT),
        };
        let r = self.prim_or_js(Opcode::JsBinop(k), vec![x, y], MType::val(tags));
        if tags == TagSet::INT32 {
            // Always an int32: unboxed, the guard never fails.
            let i = self.guard(Opcode::GuardUnbox(UnboxKind::I32), vec![r], MType::I32_TOP);
            self.push(i, Ty::I32);
        } else {
            self.push(r, Ty::Val(tags));
        }
    }

    fn js_unop(&mut self, u: JsUnop, a: Slot) {
        let x = self.boxed(a);
        let tags = match u {
            JsUnop::Pos => TagSet::NUMBER,
            _ => TagSet::prims(crate::opsem::NUM | PRIM_BIGINT),
        };
        let r = self.prim_or_js(Opcode::JsUnop(u), vec![x], MType::val(tags));
        self.push(r, Ty::Val(tags));
    }
}
