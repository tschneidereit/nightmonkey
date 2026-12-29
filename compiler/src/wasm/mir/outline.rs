//! In-module functions for work that is the same at every site of an operation,
//! for the sites that call them instead of doing it inline.

use super::abi::*;
use crate::mir::types::TagSet;
use crate::opsem::{PRIM_BIGINT, PRIM_BOOLEAN, PRIM_DOUBLE, PRIM_INT32, PRIM_NULL, PRIM_STRING, PRIM_SYMBOL, PRIM_UNDEFINED};
use crate::region_shape::{
    ELEM_ADD_KEY_OFF, ELEM_ADD_ROWS, ELEM_ADD_ROW_BYTES, MEGA_SET_ABS_SLOT_OFF, MEGA_SET_SLOT_ENC_OFF,
    SITE_WORD_ARGC_BITS, SITE_WORD_OFFSET_BITS, STRLIT_ELEM_ADD_OFF, STRLIT_STACK_TOP_ADDR_OFF, STRLIT_STAMP_EPOCH_OFF,
};
use crate::source::HostAddrs;
use crate::wasm::baseline::layout::SiteWord;
use crate::wasm::translate::*;
use crate::wasm::translate::FIXED_SLOTS_BASE;
use waffle::{Block, BlockTarget, Func, Module, Operator, Terminator, Type, Value};

/// The words of a property's store descriptor (`store_desc`), before its types and adds.
const DESC_ATOM: u32 = 0;
const DESC_FLAGS: u32 = 4;
const DESC_TYPES: u32 = 8;
const DESC_ADDS: u32 = 12;
const DESC_ROWS: u32 = 16;

/// The type list has every class with a prediction for the property.
const DESC_COMPLETE: u32 = 1;
/// The adds that the analysis predicts aren't known.
const DESC_UNKNOWN_ADDS: u32 = 2;

/// The mask of `tags` by the low bits of a value's tag, with bit 0 for doubles.
fn tag_mask(tags: TagSet) -> u32 {
    let mut mask = 0;
    for (prim, tag) in [
        (PRIM_INT32, TAG_INT32 as u32),
        (PRIM_BOOLEAN, TAG_BOOLEAN as u32),
        (PRIM_UNDEFINED, TAG_UNDEFINED as u32),
        (PRIM_NULL, TAG_NULL as u32),
        (PRIM_STRING, TAG_STRING as u32),
        (PRIM_SYMBOL, TAG_SYMBOL as u32),
        (PRIM_BIGINT, TAG_BIGINT_HI),
    ] {
        if tags.prims.intersects(prim) {
            mask |= 1 << (tag & 31);
        }
    }
    mask |= u32::from(tags.prims.intersects(PRIM_DOUBLE));
    mask |= u32::from(tags.object) << (TAG_OBJECT as u32 & 31);
    mask | u32::from(tags.magic) << (TAG_MAGIC as u32 & 31)
}

/// The descriptor of a store to the property `atom`: the types that classes predict
/// for it (whether these are `complete`), and the adds that the analysis predicts
/// (layout, slot offset).
pub fn store_desc(atom: u32, types: &[(u32, TagSet)], complete: bool, adds: &[(u32, u32)]) -> Vec<u32> {
    let mut flags = if complete { DESC_COMPLETE } else { 0 };
    if adds == super::lower::UNKNOWN_ADD_PREDS {
        flags |= DESC_UNKNOWN_ADDS;
    }
    let len = |n: usize| u32::try_from(n).unwrap();
    let mut desc = vec![atom, flags, len(types.len()), len(adds.len())];
    desc.extend(types.iter().flat_map(|&(key, tags)| [key, tag_mask(tags)]));
    desc.extend(adds.iter().flat_map(|&(key, offset)| [key, offset]));
    desc
}

impl RawEmit {
    fn st32(&mut self, addr: Value, offset: u32, value: Value) {
        let memory = self.marg(2, offset);
        self.store(Operator::I32Store { memory }, addr, value);
    }

    fn br(&mut self, block: Block, args: Vec<Value>) {
        self.body.set_terminator(self.cur, Terminator::Br { target: BlockTarget { block, args } });
    }

    /// Continues in a new block if `cond`, else branches to `fail`.
    fn check(&mut self, cond: Value, fail: Block) {
        let next = self.body.add_block();
        self.condbr(cond, next, fail);
        self.cur = next;
    }

    fn eq_k(&mut self, a: Value, k: u32) -> Value {
        let k = self.i32c(k);
        self.bin(Operator::I32Eq, a, k, Type::I32)
    }

    fn and_k(&mut self, a: Value, k: u32) -> Value {
        let k = self.i32c(k);
        self.bin(Operator::I32And, a, k, Type::I32)
    }

    fn add_k(&mut self, a: Value, k: u32) -> Value {
        let k = self.i32c(k);
        self.bin(Operator::I32Add, a, k, Type::I32)
    }

    fn and(&mut self, a: Value, b: Value) -> Value {
        self.bin(Operator::I32And, a, b, Type::I32)
    }

    fn eq(&mut self, a: Value, b: Value) -> Value {
        self.bin(Operator::I32Eq, a, b, Type::I32)
    }

    fn tag(&mut self, v: Value) -> Value {
        let k = self.i64c(32);
        let hi = self.bin(Operator::I64ShrU, v, k, Type::I64);
        self.un(Operator::I32WrapI64, hi, Type::I32)
    }

    fn push(&mut self, def: waffle::ValueDef) -> Value {
        let v = self.body.add_value(def);
        self.body.append_to_block(self.cur, v);
        v
    }

    pub(in crate::wasm) fn call(&mut self, f: Func, args: &[Value], ret: Option<Type>) -> Value {
        let args = self.body.arg_pool.from_iter(args.iter().copied());
        let tys = ret.map_or_else(Default::default, |t| self.body.single_type_list(t));
        let v = self.body.add_value(waffle::ValueDef::Operator(Operator::Call { function_index: f }, args, tys));
        self.body.append_to_block(self.cur, v);
        v
    }

    /// Loops over the rows of two words from `rows` to `end`: returns the loop's head
    /// and the row's address. Continues in the loop, and goes to `done` after the last row.
    fn each_row(&mut self, rows: Value, end: Value, done: BlockTarget) -> (Block, Value) {
        let (head, body) = (self.body.add_block(), self.body.add_block());
        let at = self.body.add_blockparam(head, Type::I32);
        self.br(head, vec![rows]);
        self.cur = head;
        let more = self.bin(Operator::I32LtU, at, end, Type::I32);
        let to = BlockTarget { block: body, args: vec![] };
        crate::wasm::branch_on(&mut self.body, self.cur, more, to, done);
        self.cur = body;
        (head, at)
    }

    /// The address after `n` rows of two words at `rows`.
    fn end_of_rows(&mut self, rows: Value, n: Value) -> Value {
        let three = self.i32c(3);
        let size = self.bin(Operator::I32Shl, n, three, Type::I32);
        self.bin(Operator::I32Add, rows, size, Type::I32)
    }
}

/// `night_prop_set(cx, recv, val, way, desc) -> code`: a property store as the inline
/// arms do it (the site's `way`, the megamorphic table, the recorded add of the site or
/// of the element-add table), with the property's descriptor (`store_desc`) at `desc`.
/// The code is 0 if the value was stored. Else nothing has happened, bit 0 is set, and
/// bit 1 is the runtime's flag for a value of the type that the object's class predicts.
///
/// It neither runs JS nor allocates, except for a store buffer entry.
pub fn build_prop_set(m: &mut Module, h: &Helpers) -> Func {
    let sig = m.signatures.push(waffle::SignatureData {
        params: vec![Type::I32, Type::I64, Type::I64, Type::I32, Type::I32],
        returns: vec![Type::I32],
    });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let [cx, recv, val, way, desc] = [0, 1, 2, 3, 4].map(|i| e.param(i));
    let (miss, untyped) = (e.body.add_block(), e.body.add_block());

    // The class word and the tests on it are the same for a store and an add.
    let tag = e.tag(recv);
    let is_obj = e.eq_k(tag, TAG_OBJECT as u32);
    e.check(is_obj, untyped);
    let obj = e.un(Operator::I32WrapI64, recv, Type::I32);
    let shape = e.ld32(obj, SHAPE_OFFSET);
    let w = e.ld32(obj, OBJ_CLASS_IDX_OFFSET);
    // The class: the stamped identity, or the early key of an object under construction.
    let sent = e.and_k(w, CLASS_WORD_SENTINEL);
    let shift = e.i32c(EARLY_KEY_SHIFT);
    let early = e.bin(Operator::I32ShrU, w, shift, Type::I32);
    let early = e.and_k(early, EARLY_KEY_MAX);
    let stamped = e.and_k(w, 0xFFFF);
    let key = e.sel(Type::I32, early, stamped, sent);

    // Whether the value is of the type that the class predicts.
    let typed = e.body.add_block();
    let conforms = e.body.add_blockparam(typed, Type::I32);
    let (any, none) = (e.body.add_block(), e.body.add_block());
    e.condbr(key, any, none);
    e.cur = none;
    let zero = e.i32c(0);
    e.br(typed, vec![zero]);
    e.cur = any;
    let rows = e.add_k(desc, DESC_ROWS);
    let n = e.ld32(desc, DESC_TYPES);
    let end = e.end_of_rows(rows, n);
    let other = e.body.add_block();
    let (head, at) = e.each_row(rows, end, BlockTarget { block: other, args: vec![] });
    let k = e.ld32(at, 0);
    let same = e.eq(k, key);
    let (found, next) = (e.body.add_block(), e.body.add_block());
    e.condbr(same, found, next);
    e.cur = next;
    let at2 = e.add_k(at, 8);
    e.br(head, vec![at2]);
    e.cur = found;
    let mask = e.ld32(at, 4);
    let vtag = e.tag(val);
    let clear = e.i32c(TAG_CLEAR);
    let double = e.bin(Operator::I32LtU, vtag, clear, Type::I32);
    let zero = e.i32c(0);
    // Shifts by the low bits of the tag, as in `tag_mask`.
    let by = e.sel(Type::I32, zero, vtag, double);
    let bit = e.bin(Operator::I32ShrU, mask, by, Type::I32);
    let bit = e.and_k(bit, 1);
    e.br(typed, vec![bit]);
    // A class that isn't in a complete list has no prediction for the property.
    e.cur = other;
    let flags = e.ld32(desc, DESC_FLAGS);
    let complete = e.and_k(flags, DESC_COMPLETE);
    e.br(typed, vec![complete]);

    e.cur = miss;
    let one = e.i32c(1);
    let flag = e.bin(Operator::I32Shl, conforms, one, Type::I32);
    let code = e.bin(Operator::I32Or, flag, one, Type::I32);
    e.ret(vec![code]);
    e.cur = untyped;
    let one = e.i32c(1);
    e.ret(vec![one]);

    // The slot: in the site's way or in the megamorphic table.
    e.cur = typed;
    let (store, add) = (e.body.add_block(), e.body.add_block());
    let row = e.body.add_blockparam(store, Type::I32);
    let way_shape = e.ld32(way, IC_SET_RECVSHAPE);
    let hit = e.eq(way_shape, shape);
    let (own, poly) = (e.body.add_block(), e.body.add_block());
    e.condbr(hit, own, poly);
    e.cur = own;
    // Both kinds of row have the encoded slot and the absolute slot next to each other.
    const { assert!(IC_SET_ABSSLOT == IC_SET_SLOTENC + 4 && MEGA_SET_ABS_SLOT_OFF == MEGA_SET_SLOT_ENC_OFF + 4) };
    let at = e.add_k(way, IC_SET_SLOTENC);
    e.br(store, vec![at]);
    e.cur = poly;
    let is_poly = e.eq_k(way_shape, IC_POLY_SENTINEL);
    let mega = e.body.add_block();
    e.condbr(is_poly, mega, add);
    e.cur = mega;
    let atom = e.ld32(desc, DESC_ATOM);
    let entry = e.call(h.ic_set_cold, &[shape, way, atom], Some(Type::I64));
    let entry = e.un(Operator::I32WrapI64, entry, Type::I32);
    e.check(entry, miss);
    let at = e.add_k(entry, MEGA_SET_SLOT_ENC_OFF);
    e.br(store, vec![at]);

    e.cur = store;
    clear_types(e, obj, w, conforms, miss);
    let enc = e.ld32(row, 0);
    let dynamic = e.and_k(enc, 1);
    let off = e.and_k(enc, !1);
    let slots = e.ld32(obj, NATIVE_SLOTS_OFFSET);
    let base = e.sel(Type::I32, slots, obj, dynamic);
    let addr = e.bin(Operator::I32Add, base, off, Type::I32);
    let zone = e.ld32(cx, JSCONTEXT_ZONE_OFFSET);
    let marking = e.ld32(zone, ZONE_NEEDS_BARRIER_OFFSET);
    let (pre, write) = (e.body.add_block(), e.body.add_block());
    e.condbr(marking, pre, write);
    e.cur = pre;
    let memory = e.marg(3, 0);
    let old = e.load(Operator::I64Load { memory }, addr, Type::I64);
    e.call(h.pre_write_barrier, &[old], None);
    e.br(write, vec![]);
    e.cur = write;
    e.store(Operator::I64Store { memory }, addr, val);
    let abs = e.ld32(row, 4);
    finish(e, h, recv, obj, abs, val);

    // The add of a property: the site's row, or that of the table for this shape.
    e.cur = add;
    let own = e.add_k(way, IC_TRANS_ROW_OFF);
    let old = e.ld32(own, IC_TRANS_OLDSHAPE);
    let hit = e.eq(old, shape);
    let (replay, probe) = (e.body.add_block(), e.body.add_block());
    let row = e.body.add_blockparam(replay, Type::I32);
    let to = |block, args| BlockTarget { block, args };
    crate::wasm::branch_on(&mut e.body, e.cur, hit, to(replay, vec![own]), to(probe, vec![]));
    e.cur = probe;
    let atom = e.ld32(desc, DESC_ATOM);
    let three = e.i32c(3);
    let h1 = e.bin(Operator::I32ShrU, shape, three, Type::I32);
    let k1 = e.i32c(2654435761);
    let h1 = e.bin(Operator::I32Mul, h1, k1, Type::I32);
    let k2 = e.i32c(0x9e37_79b9);
    let h2 = e.bin(Operator::I32Mul, atom, k2, Type::I32);
    let hash = e.bin(Operator::I32Xor, h1, h2, Type::I32);
    let idx = e.and_k(hash, ELEM_ADD_ROWS - 1);
    let stride = e.i32c(ELEM_ADD_ROW_BYTES);
    let off = e.bin(Operator::I32Mul, idx, stride, Type::I32);
    let table = e.i32c(h.strlit_slot + STRLIT_ELEM_ADD_OFF);
    let table = e.ld32(table, 0);
    let shared = e.bin(Operator::I32Add, table, off, Type::I32);
    let atom2 = e.ld32(shared, ELEM_ADD_KEY_OFF);
    let same = e.eq(atom, atom2);
    e.check(same, miss);
    let old = e.ld32(shared, IC_TRANS_OLDSHAPE);
    let same = e.eq(old, shape);
    e.check(same, miss);
    e.br(replay, vec![shared]);

    e.cur = replay;
    let slot = e.ld32(row, IC_TRANS_SLOTOFF);
    e.check(slot, miss);
    // Every recorded prototype still has its shape.
    let ready = e.body.add_block();
    for i in 0..IC_TRANS_PROTO_HOPS {
        let off = IC_TRANS_PROTO0 + IC_TRANS_PROTO_ROW_BYTES * i;
        let proto = e.ld32(row, off);
        e.check(proto, ready);
        let want = e.ld32(row, off + 4);
        let live = e.ld32(proto, SHAPE_OFFSET);
        let same = e.eq(live, want);
        e.check(same, miss);
    }
    e.br(ready, vec![]);
    e.cur = ready;
    let slots = e.and_k(w, CLASS_WORD_SLOTS);
    let (keyed, go, go_marked) = (e.body.add_block(), e.body.add_block(), e.body.add_block());
    let add_types = e.body.add_block();
    e.condbr(slots, keyed, go);
    // An object with SLOTS keeps it if the add is a predicted one, or past the slots of
    // the layout and of all its extensions (the bound of the layout in its cell).
    e.cur = keyed;
    let three = e.i32c(3);
    let cell = e.bin(Operator::I32Shl, key, three, Type::I32);
    let cell = e.add_k(cell, h.this_cells_base.wrapping_sub(8));
    let bound = e.ld32(cell, 0);
    let closed = e.and_k(w, CLASS_WORD_SENTINEL | CLASS_WORD_CLOSED);
    let closed = e.eq_k(closed, CLASS_WORD_CLOSED);
    let open = e.un(Operator::I32Eqz, closed, Type::I32);
    e.check(open, miss);
    let zero = e.i32c(0);
    let known = e.bin(Operator::I32Ne, bound, zero, Type::I32);
    let has_key = e.bin(Operator::I32Ne, key, zero, Type::I32);
    let known = e.and(known, has_key);
    let past = e.bin(Operator::I32GeU, slot, bound, Type::I32);
    let past = e.and(past, known);
    let list = e.body.add_block();
    e.condbr(past, go, list);
    e.cur = list;
    let rows = e.add_k(desc, DESC_ROWS);
    let n = e.ld32(desc, DESC_TYPES);
    let rows = e.end_of_rows(rows, n);
    let n = e.ld32(desc, DESC_ADDS);
    let end = e.end_of_rows(rows, n);
    let unlisted = e.body.add_block();
    let (head, at) = e.each_row(rows, end, BlockTarget { block: unlisted, args: vec![] });
    let k = e.ld32(at, 0);
    let same = e.eq(k, key);
    let off = e.ld32(at, 4);
    let here = e.eq(off, slot);
    let hit = e.and(same, here);
    let next = e.body.add_block();
    e.condbr(hit, go, next);
    e.cur = next;
    let at2 = e.add_k(at, 8);
    e.br(head, vec![at2]);
    // Not a predicted add of this layout: allowed past the layout's own fields, if the
    // object is stamped. The object then no longer advances to an extension.
    e.cur = unlisted;
    let flags = e.ld32(desc, DESC_FLAGS);
    let unknown = e.and_k(flags, DESC_UNKNOWN_ADDS);
    let unknown = e.un(Operator::I32Eqz, unknown, Type::I32);
    let own = e.ld32(cell, 4);
    let beyond = e.bin(Operator::I32GeU, slot, own, Type::I32);
    let is_stamped = e.un(Operator::I32Eqz, sent, Type::I32);
    let ok = e.and(beyond, is_stamped);
    let ok = e.and(ok, known);
    let ok = e.and(ok, unknown);
    e.check(ok, miss);
    let (head, at) = e.each_row(rows, end, BlockTarget { block: go_marked, args: vec![] });
    let k = e.ld32(at, 0);
    let same = e.eq(k, key);
    let next = e.body.add_block();
    e.condbr(same, miss, next);
    e.cur = next;
    let at2 = e.add_k(at, 8);
    e.br(head, vec![at2]);

    e.cur = go;
    clear_types(e, obj, w, conforms, miss);
    e.br(add_types, vec![]);
    e.cur = go_marked;
    clear_types(e, obj, w, conforms, miss);
    let w = e.ld32(obj, OBJ_CLASS_IDX_OFFSET);
    let bit = e.i32c(CLASS_WORD_ADV_INELIGIBLE);
    let w = e.bin(Operator::I32Or, w, bit, Type::I32);
    e.st32(obj, OBJ_CLASS_IDX_OFFSET, w);
    e.br(add_types, vec![]);
    e.cur = add_types;
    let addr = e.bin(Operator::I32Add, obj, slot, Type::I32);
    e.store(Operator::I64Store { memory }, addr, val);
    let new_shape = e.ld32(row, IC_TRANS_NEWSHAPE);
    e.st32(obj, SHAPE_OFFSET, new_shape);
    let abs = e.ld32(row, IC_TRANS_ABSSLOT);
    finish(e, h, recv, obj, abs, val);

    m.funcs.push(waffle::FuncDecl::Body(sig, "night_prop_set".to_string(), emit.body))
}

/// The duty of a store to the class word `w` of `obj`. If the value doesn't conform,
/// TYPES is dropped, unless the object is stamped. Then the store goes to `miss`, the
/// runtime's.
fn clear_types(e: &mut RawEmit, obj: Value, w: Value, conforms: Value, miss: Block) {
    let (stale, done) = (e.body.add_block(), e.body.add_block());
    let typed = e.and_k(w, CLASS_WORD_SHALLOW);
    let zero = e.i32c(0);
    let drop = e.sel(Type::I32, zero, typed, conforms);
    e.condbr(drop, stale, done);
    e.cur = stale;
    let sent = e.and_k(w, CLASS_WORD_SENTINEL);
    e.check(sent, miss);
    let w = e.bin(Operator::I32Xor, w, drop, Type::I32);
    e.st32(obj, OBJ_CLASS_IDX_OFFSET, w);
    e.br(done, vec![]);
    e.cur = done;
}

/// The post-barrier of a store of `val` to slot `abs` of `obj` (boxed: `recv`), then the
/// return.
fn finish(e: &mut RawEmit, h: &Helpers, recv: Value, obj: Value, abs: Value, val: Value) {
    let done = e.body.add_block();
    let chunk = e.and_k(obj, NOT_CHUNK_MASK);
    let nursery = e.ld32(chunk, CHUNK_STORE_BUFFER_OFFSET);
    let tenured = e.body.add_block();
    e.condbr(nursery, done, tenured);
    e.cur = tenured;
    let tag = e.tag(val);
    let min = e.i32c(VAL_GCTHING_TAG_MIN);
    let is_gc = e.bin(Operator::I32GeU, tag, min, Type::I32);
    e.check(is_gc, done);
    let cell = e.un(Operator::I32WrapI64, val, Type::I32);
    let chunk = e.and_k(cell, NOT_CHUNK_MASK);
    let buffer = e.ld32(chunk, CHUNK_STORE_BUFFER_OFFSET);
    e.check(buffer, done);
    e.call(h.post_write_barrier, &[recv, abs, val], None);
    e.br(done, vec![]);
    e.cur = done;
    let zero = e.i32c(0);
    e.ret(vec![zero]);
}

/// `night_call` and the constants in it that are only known once all scripts are translated.
pub struct SharedCall {
    pub func: Func,
    pub body: waffle::FunctionBody,
    /// As in `Outcome::Compiled::body_off_patches`.
    pub body_off: Value,
    /// The address of the shared row of the call cells.
    pub trash_cell: Value,
}

/// `night_call(cx, vp, frame, site, argc, cell) -> code`: the call of a site outside of
/// loops. The callee, `this` and the actuals are at `vp + frame`, and the caller's site
/// word (which must be a `Leaf`) is at `vp + site`. The result is stored after the
/// actuals. `argc` is as `argc_with_use` returns it. The code is 0 if the call returned
/// and no stamp was demoted, 1 if one was, and 2 for an exception.
pub fn build_call(m: &mut Module, h: &Helpers) -> SharedCall {
    /// The headroom of `js_call_op`.
    const HEADROOM: u32 = 64 * 1024;
    let sig = m.signatures.push(waffle::SignatureData {
        params: vec![Type::I32; 6],
        returns: vec![Type::I32],
    });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let [cx, vp, frame, site, argc_use, cell] = [0, 1, 2, 3, 4, 5].map(|i| e.param(i));
    let epoch_addr = e.i32c(h.strlit_slot + STRLIT_STAMP_EPOCH_OFF);
    let before = e.ld32(epoch_addr, 0);
    let base = e.bin(Operator::I32Add, vp, frame, Type::I32);
    let argc = e.and_k(argc_use, !(1 << crate::region_shape::CALL_RESULT_UNUSED_SHIFT));
    let three = e.i32c(3);
    let size = e.bin(Operator::I32Shl, argc, three, Type::I32);
    let end = e.bin(Operator::I32Add, base, size, Type::I32);
    let top = e.add_k(end, 16);
    let memory = e.marg(3, 0);
    let callee = e.load(Operator::I64Load { memory }, base, Type::I64);

    // The classify: the site's cell, then `night_call_classify`.
    let known = e.body.add_block();
    let [funcidx, script, native] = [0; 3].map(|_| e.body.add_blockparam(known, Type::I32));
    let cached = e.load(Operator::I64Load { memory }, cell, Type::I64);
    let hit = e.bin(Operator::I64Eq, callee, cached, Type::I32);
    let (own, miss) = (e.body.add_block(), e.body.add_block());
    e.condbr(hit, own, miss);
    e.cur = own;
    let f = e.ld32(cell, CALL_CELL_FUNCIDX);
    let sc = e.ld32(cell, CALL_CELL_SCRIPT);
    let zero = e.i32c(0);
    let n = e.sel(Type::I32, zero, sc, f);
    e.br(known, vec![f, sc, n]);
    e.cur = miss;
    let trash_cell = e.i32c(CALL_CELL_ADDR_PLACEHOLDER);
    let args = e.body.arg_pool.from_iter([callee, cell, trash_cell].into_iter());
    let tys = e.body.type_pool.from_iter([Type::I32; 3].into_iter());
    let c = e.push(waffle::ValueDef::Operator(Operator::Call { function_index: h.call_classify }, args, tys));
    let [f, sc, n] = [0, 1, 2].map(|i| e.push(waffle::ValueDef::PickOutput(c, i, Type::I32)));
    e.br(known, vec![f, sc, n]);

    // A compiled body, if the stack has room for its frame.
    e.cur = known;
    let done = e.body.add_block();
    let ok = e.body.add_blockparam(done, Type::I32);
    let last = e.add_k(top, HEADROOM - 1);
    let span = e.bin(Operator::I32Xor, last, vp, Type::I32);
    let stack = e.i32c(1 << crate::region_shape::VALUE_STACK_LOG2);
    let fits = e.bin(Operator::I32LtU, span, stack, Type::I32);
    let zero = e.i32c(0);
    let compiled = e.sel(Type::I32, funcidx, zero, fits);
    let (enter, other) = (e.body.add_block(), e.body.add_block());
    e.condbr(compiled, enter, other);
    e.cur = enter;
    // The site word becomes that of a `Call` (`SiteWord::encode`), if the fields fit.
    let site = e.bin(Operator::I32Add, vp, site, Type::I32);
    let word = e.load(Operator::I64Load { memory }, site, Type::I64);
    let offset = e.bin(Operator::I32ShrU, frame, three, Type::I32);
    let (word_b, run) = (e.body.add_block(), e.body.add_block());
    let fits = |e: &mut RawEmit, v: Value, bits: u32| {
        let bits = e.i32c(bits);
        let rest = e.bin(Operator::I32ShrU, v, bits, Type::I32);
        e.un(Operator::I32Eqz, rest, Type::I32)
    };
    let a = fits(e, offset, SITE_WORD_OFFSET_BITS);
    let b = fits(e, argc, SITE_WORD_ARGC_BITS);
    let ok_word = e.and(a, b);
    let low = e.un(Operator::I32WrapI64, word, Type::I32);
    let ok_word = e.and(ok_word, low);
    e.condbr(ok_word, word_b, run);
    e.cur = word_b;
    let shifted = |e: &mut RawEmit, v: Value, by: u32| {
        let v = e.un(Operator::I64ExtendI32U, v, Type::I64);
        let by = e.i64c(u64::from(by));
        e.bin(Operator::I64Shl, v, by, Type::I64)
    };
    let offset = shifted(e, offset, SiteWord::OFFSET_SHIFT);
    let count = shifted(e, argc, SiteWord::ARGC_SHIFT);
    let two = e.i64c(2);
    let word = e.bin(Operator::I64Or, word, two, Type::I64);
    let word = e.bin(Operator::I64Or, word, offset, Type::I64);
    let word = e.bin(Operator::I64Or, word, count, Type::I64);
    e.store(Operator::I64Store { memory }, site, word);
    e.br(run, vec![]);
    e.cur = run;
    // Bodies are a fixed number of table slots below their adapters (`wasm/mod.rs`).
    let body_off = e.i32c(u32::MAX);
    let slot = e.bin(Operator::I32Sub, funcidx, body_off, Type::I32);
    let undef = e.i64c(TAG_UNDEFINED << 32);
    let args = e.body.arg_pool.from_iter([cx, base, argc, top, script, undef, slot].into_iter());
    let tys = e.body.type_pool.from_iter([Type::I32; 2].into_iter());
    let op = Operator::CallIndirect { sig_index: h.night_abi_sig2, table_index: h.indirect_table };
    let c = e.push(waffle::ValueDef::Operator(op, args, tys));
    let err = e.push(waffle::ValueDef::PickOutput(c, 0, Type::I32));
    let returned = e.un(Operator::I32Eqz, err, Type::I32);
    e.br(done, vec![returned]);

    // A native, or anything else.
    e.cur = other;
    let (direct, not_direct) = (e.body.add_block(), e.body.add_block());
    let one = e.i32c(1);
    let has_code = e.bin(Operator::I32GtU, native, one, Type::I32);
    e.condbr(has_code, direct, not_direct);
    e.cur = direct;
    let top_slot = e.i32c(h.strlit_slot + STRLIT_STACK_TOP_ADDR_OFF);
    let top_addr = e.ld32(top_slot, 0);
    e.st32(top_addr, 0, top);
    let args = e.body.arg_pool.from_iter([cx, argc, base, native].into_iter());
    let tys = e.body.single_type_list(Type::I32);
    let op = Operator::CallIndirect { sig_index: h.native_sig, table_index: h.indirect_table };
    let returned = e.push(waffle::ValueDef::Operator(op, args, tys));
    let rval = e.load(Operator::I64Load { memory }, base, Type::I64);
    e.store(Operator::I64Store { memory }, top, rval);
    e.br(done, vec![returned]);
    e.cur = not_direct;
    let (dispatch, generic) = (e.body.add_block(), e.body.add_block());
    e.condbr(native, dispatch, generic);
    e.cur = dispatch;
    let returned = e.call(h.native_dispatch, &[cx, top, base, argc_use, cell], Some(Type::I32));
    e.br(done, vec![returned]);
    e.cur = generic;
    let returned = e.call(h.call, &[cx, top, base, argc_use], Some(Type::I32));
    e.br(done, vec![returned]);

    e.cur = done;
    let after = e.ld32(epoch_addr, 0);
    let moved = e.bin(Operator::I32Ne, before, after, Type::I32);
    let two = e.i32c(2);
    let code = e.sel(Type::I32, moved, two, ok);
    e.ret(vec![code]);
    let func = m.funcs.push(waffle::FuncDecl::Compiled(sig, "night_call".to_string(), vec![]));
    SharedCall { func, body: emit.body, body_off, trash_cell }
}

impl RawEmit {
    /// An address in the engine, which the runtime also stores at `slot`.
    fn host_addr(&mut self, addr: Option<u32>, slot: u32) -> Value {
        match addr {
            Some(addr) if addr != 0 => self.i32c(addr),
            _ => {
                let slot = self.i32c(slot);
                self.ld32(slot, 0)
            }
        }
    }

    /// Allocates `total` bytes in the nursery, else branches to `fail`.
    fn nursery_bump(&mut self, h: &Helpers, host: Option<HostAddrs>, total: Value, fail: Block) -> Value {
        let posp = self.host_addr(host.map(|h| h.nursery_position), h.nursery_pos_slot);
        let pos = self.ld32(posp, 0);
        let next = self.bin(Operator::I32Add, pos, total, Type::I32);
        let endp = self.host_addr(host.map(|h| h.nursery_end), h.nursery_end_slot);
        let end = self.ld32(endp, 0);
        let fits = self.bin(Operator::I32LeU, next, end, Type::I32);
        self.check(fits, fail);
        self.st32(posp, 0, next);
        pos
    }

    fn ld64(&mut self, addr: Value, offset: u32) -> Value {
        let memory = self.marg(3, offset);
        self.load(Operator::I64Load { memory }, addr, Type::I64)
    }

    fn st64(&mut self, addr: Value, offset: u32, value: Value) {
        let memory = self.marg(3, offset);
        self.store(Operator::I64Store { memory }, addr, value);
    }

    fn return_object(&mut self, obj: Value) {
        let payload = self.un(Operator::I64ExtendI32U, obj, Type::I64);
        let tag = self.i64c(TAG_OBJECT << 32);
        let boxed = self.bin(Operator::I64Or, payload, tag, Type::I64);
        self.ret(vec![boxed]);
    }

    /// Returns what the runtime's `f(cx, top, ...) -> ok` stored at `top`, or 0 if it threw.
    fn return_slow(&mut self, f: Func, params: &[Value]) {
        let ok = self.call(f, params, Some(Type::I32));
        let threw = self.body.add_block();
        self.check(ok, threw);
        let memory = self.marg(3, 0);
        let obj = self.load(Operator::I64Load { memory }, params[1], Type::I64);
        self.ret(vec![obj]);
        self.cur = threw;
        let zero = self.i64c(0);
        self.ret(vec![zero]);
    }
}

/// `night_new_object(cx, top, cell, nslots) -> obj` and, if `array`,
/// `night_new_array(cx, top, length, cell) -> obj`: a literal from its site's cell, as
/// `alloc_inline` makes it, else from the runtime. Returns 0 for an exception. It may
/// collect, so the caller roots what is live.
pub fn build_new_literal(m: &mut Module, h: &Helpers, host: Option<HostAddrs>, array: bool) -> Func {
    use crate::region_shape::{ALLOC_CELL_FREE_LIST_OFF, ALLOC_CELL_TENURED_SHAPE_OFF, ALLOC_CELL_THING_SIZE_OFF, ALLOC_SITE_COUNT_OFF};
    let sig = m.signatures.push(waffle::SignatureData { params: vec![Type::I32; 4], returns: vec![Type::I64] });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let params = [0, 1, 2, 3].map(|i| e.param(i));
    let cell = params[if array { 3 } else { 2 }];
    let (fail, tenured, init) = (e.body.add_block(), e.body.add_block(), e.body.add_block());
    let obj = e.body.add_blockparam(init, Type::I32);
    let shape = e.body.add_blockparam(init, Type::I32);
    let nursery_shape = e.ld32(cell, 0);
    e.check(nursery_shape, tenured);
    let total = e.ld32(cell, 4);
    let pos = e.nursery_bump(h, host, total, fail);
    let header = e.ld32(cell, 16);
    e.st32(pos, 0, header);
    // The site's count, for pretenuring.
    let count = e.ld32(header, ALLOC_SITE_COUNT_OFF);
    let count = e.add_k(count, 1);
    e.st32(header, ALLOC_SITE_COUNT_OFF, count);
    let new = e.add_k(pos, NURSERY_HEADER_BYTES);
    e.br(init, vec![new, nursery_shape]);

    // From the span at the start of the free list's arena.
    e.cur = tenured;
    let list = e.ld32(cell, ALLOC_CELL_FREE_LIST_OFF);
    e.check(list, fail);
    let size = e.ld32(cell, ALLOC_CELL_THING_SIZE_OFF);
    let span = e.ld32(list, 0);
    let (first_m, last_m) = (e.marg(1, 0), e.marg(1, 2));
    let first = e.load(Operator::I32Load16U { memory: first_m }, span, Type::I32);
    let last = e.load(Operator::I32Load16U { memory: last_m }, span, Type::I32);
    let more = e.bin(Operator::I32LtU, first, last, Type::I32);
    e.check(more, fail);
    let next = e.bin(Operator::I32Add, first, size, Type::I32);
    e.store(Operator::I32Store16 { memory: first_m }, span, next);
    let new = e.bin(Operator::I32Add, span, first, Type::I32);
    let tenured_shape = e.ld32(cell, ALLOC_CELL_TENURED_SHAPE_OFF);
    e.br(init, vec![new, tenured_shape]);

    e.cur = init;
    e.st32(obj, SHAPE_OFFSET, shape);
    let zero = e.i32c(0);
    e.st32(obj, OBJ_CLASS_IDX_OFFSET, zero);
    let slots = e.ld32(cell, 8);
    e.st32(obj, NATIVE_SLOTS_OFFSET, slots);
    let elements = e.ld32(cell, 12);
    if array {
        let elements = e.bin(Operator::I32Add, obj, elements, Type::I32);
        e.st32(obj, OBJ_ELEMENTS_OFFSET, elements);
        let header = e.add_k(elements, ELEMENTS_HEADER_BYTES.wrapping_neg());
        // The flags, capacity and length.
        for (from, to) in [(20, 0), (24, 8), (28, 12)] {
            let word = e.ld32(cell, from);
            e.st32(header, to, word);
        }
        e.st32(header, 4, zero);
    } else {
        e.st32(obj, OBJ_ELEMENTS_OFFSET, elements);
    }
    e.return_object(obj);
    e.cur = fail;
    e.return_slow(if array { h.new_array } else { h.new_object }, &params);
    let name = if array { "night_new_array" } else { "night_new_object" };
    m.funcs.push(waffle::FuncDecl::Body(sig, name.to_string(), emit.body))
}

/// `night_new_lambda(cx, top, env, script, index, cell) -> obj`: a closure from its site's
/// cell, as `lambda_inline` makes it, else from the runtime. Like `night_new_object`, it
/// may collect and returns 0 for an exception.
pub fn build_new_lambda(m: &mut Module, h: &Helpers, host: Option<HostAddrs>) -> Func {
    let sig = m.signatures.push(waffle::SignatureData {
        params: vec![Type::I32, Type::I32, Type::I64, Type::I32, Type::I32, Type::I32],
        returns: vec![Type::I64],
    });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let params = [0, 1, 2, 3, 4, 5].map(|i| e.param(i));
    let (env, cell) = (params[2], params[5]);
    let fail = e.body.add_block();
    let template = e.ld32(cell, LAMBDA_CELL_TEMPLATE);
    e.check(template, fail);
    let generation = e.ld32(cell, LAMBDA_CELL_GEN);
    let live = e.i32c(h.prop_ic_gen_base);
    let live = e.ld32(live, 0);
    let same = e.eq(generation, live);
    e.check(same, fail);
    let total = e.ld32(cell, 4);
    let pos = e.nursery_bump(h, host, total, fail);
    let header = e.ld32(cell, 16);
    e.st32(pos, 0, header);
    let obj = e.add_k(pos, NURSERY_HEADER_BYTES);
    let bytes = e.add_k(total, NURSERY_HEADER_BYTES.wrapping_neg());
    let (head, copy, done) = (e.body.add_block(), e.body.add_block(), e.body.add_block());
    let off = e.body.add_blockparam(head, Type::I32);
    let zero = e.i32c(0);
    e.br(head, vec![zero]);
    e.cur = head;
    let more = e.bin(Operator::I32LtU, off, bytes, Type::I32);
    e.condbr(more, copy, done);
    e.cur = copy;
    let memory = e.marg(3, 0);
    let from = e.bin(Operator::I32Add, template, off, Type::I32);
    let word = e.load(Operator::I64Load { memory }, from, Type::I64);
    let to = e.bin(Operator::I32Add, obj, off, Type::I32);
    e.store(Operator::I64Store { memory }, to, word);
    let next = e.add_k(off, 8);
    e.br(head, vec![next]);
    e.cur = done;
    let memory = e.marg(3, FUNC_ENV_SLOT_OFFSET);
    e.store(Operator::I64Store { memory }, obj, env);
    e.return_object(obj);
    e.cur = fail;
    e.return_slow(h.lambda, &params);
    m.funcs.push(waffle::FuncDecl::Body(sig, "night_new_lambda".to_string(), emit.body))
}

/// `night_accessor_probe(recv, key) -> callee`: the getter or setter of `recv` for `key`
/// (the atom, and in the low bit whether it's a setter), from the row that the runtime
/// recorded for the receiver's shape. The row applies if its holder has the recorded
/// shape and the recorded accessor in its slot. The holder of an own accessor is the
/// receiver, which can be another object than the one that made the row. Returns 0 if
/// there is no such row.
pub fn build_accessor_probe(m: &mut Module, h: &Helpers) -> Func {
    let sig = m.signatures.push(waffle::SignatureData { params: vec![Type::I64, Type::I32], returns: vec![Type::I64] });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let (recv, key) = (e.param(0), e.param(1));
    let fail = e.body.add_block();
    let tag = e.tag(recv);
    let object = e.eq_k(tag, TAG_OBJECT as u32);
    e.check(object, fail);
    let obj = e.un(Operator::I32WrapI64, recv, Type::I32);
    let shape = e.ld32(obj, SHAPE_OFFSET);
    let (three, k1, k2) = (e.i32c(3), e.i32c(2_654_435_761), e.i32c(0x9e37_79b9));
    let hash = e.bin(Operator::I32ShrU, shape, three, Type::I32);
    let hash = e.bin(Operator::I32Mul, hash, k1, Type::I32);
    let key_hash = e.bin(Operator::I32Mul, key, k2, Type::I32);
    let hash = e.bin(Operator::I32Xor, hash, key_hash, Type::I32);
    let index = e.and_k(hash, ACCESSOR_CACHE_SIZE - 1);
    let stride = e.i32c(ACCESSOR_CACHE_ENTRY_BYTES);
    let offset = e.bin(Operator::I32Mul, index, stride, Type::I32);
    let row = e.add_k(offset, h.accessor_cache_base);
    let row_shape = e.ld32(row, ACCESSOR_RECV_SHAPE);
    let row_key = e.ld32(row, ACCESSOR_ATOM_KIND);
    let (same_shape, same_key) = (e.eq(row_shape, shape), e.eq(row_key, key));
    let same = e.and(same_shape, same_key);
    e.check(same, fail);
    let enc = e.ld32(row, ACCESSOR_SLOT_ENC);
    let own = e.and_k(enc, ACCESSOR_SLOT_OWN_BIT);
    let holder = e.ld32(row, ACCESSOR_HOLDER_PTR);
    let holder = e.sel(Type::I32, obj, holder, own);
    let holder_shape = e.ld32(row, ACCESSOR_HOLDER_SHAPE);
    let live = e.ld32(holder, SHAPE_OFFSET);
    let same = e.eq(live, holder_shape);
    e.check(same, fail);
    let dynamic = e.and_k(enc, 1);
    let slots = e.ld32(holder, NATIVE_SLOTS_OFFSET);
    let base = e.sel(Type::I32, slots, holder, dynamic);
    let offset = e.and_k(enc, !(1 | ACCESSOR_SLOT_OWN_BIT));
    let slot = e.bin(Operator::I32Add, base, offset, Type::I32);
    let accessor = e.ld32(slot, 0);
    let recorded = e.ld32(row, ACCESSOR_GETTER_SETTER);
    let same = e.eq(accessor, recorded);
    e.check(same, fail);
    let callee = e.ld64(row, ACCESSOR_CALLEE);
    e.ret(vec![callee]);
    e.cur = fail;
    let zero = e.i64c(0);
    e.ret(vec![zero]);
    m.funcs.push(waffle::FuncDecl::Body(sig, "night_accessor_probe".to_string(), emit.body))
}

#[derive(Clone, Copy, PartialEq)]
pub enum BlockEnv {
    Push,
    Freshen,
    Recreate,
}

/// `night_push_block_env(cx, top, env, script, pc, cell) -> obj`,
/// `night_freshen_block_env(cx, top, env, cell) -> obj` and
/// `night_recreate_block_env(cx, top, env, cell) -> obj`: the environment of a block
/// around `env`, or in place of it with its bindings copied or uninitialized. The
/// functions allocate it from the site's cell (`NightBlockEnvCell`), or call the runtime
/// if they can't. Like `night_new_object`, they may collect and return 0 for an exception.
pub fn build_block_env(m: &mut Module, h: &Helpers, host: Option<HostAddrs>, kind: BlockEnv) -> Func {
    let reserved = crate::region_shape::BLOCK_ENV_RESERVED_SLOTS;
    let mut types = vec![Type::I32, Type::I32, Type::I64, Type::I32];
    if kind == BlockEnv::Push {
        types.extend([Type::I32; 2]);
    }
    let sig = m.signatures.push(waffle::SignatureData { params: types.clone(), returns: vec![Type::I64] });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let params: Vec<Value> = (0..types.len()).map(|i| e.param(i)).collect();
    let (env, cell) = (params[2], params[types.len() - 1]);
    let fail = e.body.add_block();
    let span = e.ld32(cell, ENV_CELL_ARMED);
    e.check(span, fail);
    let generation = e.ld32(cell, ENV_CELL_GEN);
    let live = e.i32c(h.prop_ic_gen_base);
    let live = e.ld32(live, 0);
    let same = e.eq(generation, live);
    e.check(same, fail);
    let shape = e.ld32(cell, 0);
    let old = e.un(Operator::I32WrapI64, env, Type::I32);
    if kind != BlockEnv::Push {
        let old_shape = e.ld32(old, SHAPE_OFFSET);
        let same = e.eq(old_shape, shape);
        e.check(same, fail);
    }
    let total = e.ld32(cell, 4);
    let pos = e.nursery_bump(h, host, total, fail);
    let header = e.ld32(cell, 16);
    e.st32(pos, 0, header);
    let obj = e.add_k(pos, NURSERY_HEADER_BYTES);
    e.st32(obj, SHAPE_OFFSET, shape);
    for (from, to) in [(ENV_CELL_CLASS_WORD, OBJ_CLASS_IDX_OFFSET), (8, NATIVE_SLOTS_OFFSET), (12, OBJ_ELEMENTS_OFFSET)] {
        let word = e.ld32(cell, from);
        e.st32(obj, to, word);
    }
    let slot = |i: u32| FIXED_SLOTS_BASE + 8 * i;
    let enclosing = if kind == BlockEnv::Push { env } else { e.ld64(old, slot(0)) };
    e.st64(obj, slot(0), enclosing);
    for i in 1..reserved {
        let value = e.ld64(cell, BLOCK_ENV_CELL_RESERVED + 8 * (i - 1));
        e.st64(obj, slot(i), value);
    }
    let (head, copy, done) = (e.body.add_block(), e.body.add_block(), e.body.add_block());
    let k = e.body.add_blockparam(head, Type::I32);
    let first = e.i32c(reserved);
    e.br(head, vec![first]);
    e.cur = head;
    let more = e.bin(Operator::I32LtU, k, span, Type::I32);
    e.condbr(more, copy, done);
    e.cur = copy;
    let three = e.i32c(3);
    let off = e.bin(Operator::I32Shl, k, three, Type::I32);
    let value = if kind == BlockEnv::Freshen {
        let from = e.bin(Operator::I32Add, old, off, Type::I32);
        e.ld64(from, FIXED_SLOTS_BASE)
    } else {
        e.i64c((TAG_MAGIC << 32) | MAGIC_UNINITIALIZED_LEXICAL)
    };
    let to = e.bin(Operator::I32Add, obj, off, Type::I32);
    e.st64(to, FIXED_SLOTS_BASE, value);
    let next = e.add_k(k, 1);
    e.br(head, vec![next]);
    e.cur = done;
    e.return_object(obj);
    e.cur = fail;
    let (name, slow) = match kind {
        BlockEnv::Push => ("night_push_block_env", h.push_lexical_env),
        BlockEnv::Freshen => ("night_freshen_block_env", h.freshen_lexical_env),
        BlockEnv::Recreate => ("night_recreate_block_env", h.recreate_lexical_env),
    };
    e.return_slow(slow, &params);
    m.funcs.push(waffle::FuncDecl::Body(sig, name.to_string(), emit.body))
}

/// `night_lit_init(obj, val, row) -> miss`: the definition of a property of the literal
/// `obj` (boxed) through the recorded add at `row`, as `init_prop_inline` does it. If it
/// returns 1, nothing has happened.
pub fn build_lit_init(m: &mut Module, h: &Helpers) -> Func {
    let sig = m.signatures.push(waffle::SignatureData {
        params: vec![Type::I64, Type::I64, Type::I32],
        returns: vec![Type::I32],
    });
    let mut emit = RawEmit::new(m, sig, h.mem);
    let e = &mut emit;
    let [boxed, val, row] = [0, 1, 2].map(|i| e.param(i));
    let fail = e.body.add_block();
    let obj = e.un(Operator::I32WrapI64, boxed, Type::I32);
    let shape = e.ld32(obj, SHAPE_OFFSET);
    let old = e.ld32(row, IC_TRANS_OLDSHAPE);
    let same = e.eq(old, shape);
    e.check(same, fail);
    let off = e.ld32(row, IC_TRANS_SLOTOFF);
    e.check(off, fail);
    let addr = e.bin(Operator::I32Add, obj, off, Type::I32);
    let memory = e.marg(3, 0);
    e.store(Operator::I64Store { memory }, addr, val);
    let new_shape = e.ld32(row, IC_TRANS_NEWSHAPE);
    e.st32(obj, SHAPE_OFFSET, new_shape);
    let abs = e.ld32(row, IC_TRANS_ABSSLOT);
    finish(e, h, boxed, obj, abs, val);
    e.cur = fail;
    let one = e.i32c(1);
    e.ret(vec![one]);
    m.funcs.push(waffle::FuncDecl::Body(sig, "night_lit_init".to_string(), emit.body))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The mask has the bit that `night_prop_set` tests for a value of each type.
    #[test]
    fn tag_masks() {
        let bit = |tag: u64| 1 << (tag & 31);
        let prims = |p| tag_mask(TagSet::prims(p));
        assert_eq!(prims(PRIM_DOUBLE), 1);
        assert_eq!(prims(PRIM_INT32 | PRIM_STRING), bit(TAG_INT32) | bit(TAG_STRING));
        assert_eq!(prims(PRIM_BIGINT | PRIM_SYMBOL), bit(u64::from(TAG_BIGINT_HI)) | bit(TAG_SYMBOL));
        assert_eq!(prims(PRIM_NULL | PRIM_UNDEFINED | PRIM_BOOLEAN), bit(TAG_NULL) | bit(TAG_UNDEFINED) | bit(TAG_BOOLEAN));
        assert_eq!(tag_mask(TagSet::OBJECT), bit(TAG_OBJECT));
        assert_eq!(tag_mask(TagSet::ALL).count_ones(), 10);
    }

    /// The rows of types and adds follow the four words that say how many there are.
    #[test]
    fn store_descriptors() {
        let desc = store_desc(7, &[(3, TagSet::OBJECT)], true, &[(4, 24), (5, 32)]);
        assert_eq!(desc, [7, DESC_COMPLETE, 1, 2, 3, tag_mask(TagSet::OBJECT), 4, 24, 5, 32]);
        let desc = store_desc(7, &[], false, super::super::lower::UNKNOWN_ADD_PREDS);
        assert_eq!(desc[..4], [7, DESC_UNKNOWN_ADDS, 0, 1]);
    }
}
