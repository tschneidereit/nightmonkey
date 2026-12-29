/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#ifndef night_NightIterators_h
#define night_NightIterators_h

#ifdef ENABLE_JS_NIGHTMONKEY

#  include "js/RootingAPI.h"
#  include "js/Value.h"

struct JS_PUBLIC_API JSContext;

namespace js::night {

struct NightArrayAllocCell;

/// The outcome of one step of a built-in iterator.
enum class IterStep {
  /// An exception is pending.
  Error,
  /// `next` must be called: it isn't one that is handled, or it could run
  /// script. The iterator is unchanged.
  Miss,
  /// The iterator advanced. The step's value is in `value`.
  Value,
  /// The iterator is finished. `value` is undefined.
  Done,
};

/// Sets `iter` to the result of `iterable[Symbol.iterator]()` if `iterable` is an
/// Array, a Map, a Set or an arguments object of the current realm, and the
/// method is the engine's. Sets it to null otherwise.
bool NewBuiltinIterator(JSContext* cx, JS::Handle<JSObject*> iterable,
                        JS::MutableHandle<JSObject*> iter);

/// Does what calling `next` on `iter` does, except for creating the result
/// object, if `next` is the self-hosted `next` of the engine's Array, Map, Set
/// or String iterators and `iter` is such an iterator. Fills `pairCell`, if not
/// null, if it makes an array for a key and a value.
IterStep BuiltinIteratorStep(JSContext* cx, const JS::Value& next,
                             const JS::Value& iter,
                             JS::MutableHandle<JS::Value> value,
                             NightArrayAllocCell* pairCell = nullptr);

/// Calls the self-hosted function `callee` with `thisv` natively if it is a
/// built-in iterator's `next`, or creates an iterator over an array. Sets
/// `*handled` and `rval` if so, and then handles a pending interrupt, which may
/// run script.
bool CallIteratorBuiltin(JSContext* cx, const JS::Value& callee,
                         const JS::Value& thisv,
                         JS::MutableHandle<JS::Value> rval, bool* handled);

}  // namespace js::night

#endif  // ENABLE_JS_NIGHTMONKEY

#endif  // night_NightIterators_h
