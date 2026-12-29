/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

// Native versions of the engine's self-hosted iterator functions, for
// compiled code's calls of them.

#include "runtime/NightIterators.h"

#ifdef ENABLE_JS_NIGHTMONKEY

#  include "builtin/Array.h"
#  include "builtin/MapObject.h"
#  include "builtin/SelfHostingDefines.h"
#  include "vm/ArgumentsObject.h"
#  include "vm/ArrayObject.h"
#  include "vm/Iteration.h"
#  include "vm/JSContext.h"
#  include "vm/JSFunction.h"
#  include "vm/PlainObject.h"
#  include "vm/SelfHosting.h"
#  include "vm/StringType.h"
#  include "vm/TypedArrayObject.h"

#  include "runtime/NightInlineHeap.h"
#  include "runtime/NightRuntimeData.h"

#  include "vm/JSContext-inl.h"
#  include "vm/JSObject-inl.h"
#  include "vm/NativeObject-inl.h"

using namespace js;
using js::night::IterStep;
using js::night::NightArrayAllocCell;

// `[a, b]`. Fills `cell`, if not null, for allocating another in compiled code.
static ArrayObject* NewPair(JSContext* cx, HandleValue a, HandleValue b,
                            NightArrayAllocCell* cell) {
  ArrayObject* pair = NewDenseFullyAllocatedArray(cx, 2);
  if (!pair) {
    return nullptr;
  }
  if (cell) {
    js::night::NightFillAllocCellArray(cell, pair, 2);
  }
  pair->setDenseInitializedLength(2);
  pair->initDenseElement(0, a);
  pair->initDenseElement(1, b);
  return pair;
}

// `ArrayIteratorNext`.
static IterStep ArrayStep(JSContext* cx, Handle<ArrayIteratorObject*> iter,
                          MutableHandleValue value,
                          NightArrayAllocCell* pairCell) {
  const Value& target = iter->getReservedSlot(ITERATOR_SLOT_TARGET);
  if (target.isNull()) {
    value.setUndefined();
    return IterStep::Done;
  }
  const Value& next = iter->getReservedSlot(ITERATOR_SLOT_NEXT_INDEX);
  if (!target.isObject() || !next.isInt32() || next.toInt32() == INT32_MAX) {
    return IterStep::Miss;
  }
  uint32_t index = uint32_t(next.toInt32());
  int32_t kind = iter->getReservedSlot(ARRAY_ITERATOR_SLOT_ITEM_KIND).toInt32();
  JSObject* obj = &target.toObject();

  size_t length;
  if (obj->is<ArrayObject>()) {
    ArrayObject* arr = &obj->as<ArrayObject>();
    length = arr->length();
    if (index < length && kind != ITEM_KIND_KEY) {
      if (arr->containsDenseElement(index)) {
        value.set(arr->getDenseElement(index));
      } else if (!ObjectMayHaveExtraIndexedProperties(arr)) {
        value.setUndefined();
      } else {
        // The hole is read from the prototype chain, which may run script.
        return IterStep::Miss;
      }
    }
  } else if (obj->is<ArgumentsObject>()) {
    ArgumentsObject* args = &obj->as<ArgumentsObject>();
    if (args->hasOverriddenLength()) {
      return IterStep::Miss;
    }
    length = args->initialLength();
    if (index < length && kind != ITEM_KIND_KEY &&
        !args->maybeGetElement(index, value)) {
      return IterStep::Miss;
    }
  } else if (obj->is<TypedArrayObject>()) {
    TypedArrayObject* tarr = &obj->as<TypedArrayObject>();
    // `next` throws if the buffer is detached.
    auto len = tarr->length();
    if (!len) {
      return IterStep::Miss;
    }
    length = *len;
    if (index < length && kind != ITEM_KIND_KEY) {
      if (!tarr->getElement<CanGC>(cx, index, value)) {
        return IterStep::Error;
      }
    }
  } else {
    return IterStep::Miss;
  }

  if (index >= length) {
    iter->setReservedSlot(ITERATOR_SLOT_TARGET, NullValue());
    value.setUndefined();
    return IterStep::Done;
  }
  iter->setReservedSlot(ITERATOR_SLOT_NEXT_INDEX, Int32Value(index + 1));
  if (kind == ITEM_KIND_VALUE) {
    return IterStep::Value;
  }
  RootedValue key(cx, Int32Value(index));
  if (kind == ITEM_KIND_KEY) {
    value.set(key);
    return IterStep::Value;
  }
  ArrayObject* pair = NewPair(cx, key, value, pairCell);
  if (!pair) {
    return IterStep::Error;
  }
  value.setObject(*pair);
  return IterStep::Value;
}

// `StringIteratorNext`.
static IterStep StringStep(JSContext* cx, Handle<StringIteratorObject*> iter,
                           MutableHandleValue value) {
  JSString* str = iter->getReservedSlot(ITERATOR_SLOT_TARGET).toString();
  uint32_t index =
      uint32_t(iter->getReservedSlot(ITERATOR_SLOT_NEXT_INDEX).toInt32());
  if (index >= str->length()) {
    value.setUndefined();
    return IterStep::Done;
  }
  JSLinearString* linear = str->ensureLinear(cx);
  if (!linear) {
    return IterStep::Error;
  }
  char16_t c = linear->latin1OrTwoByteChar(index);
  uint32_t count = 1;
  JSString* res;
  if (unicode::IsLeadSurrogate(c) && index + 1 < linear->length() &&
      unicode::IsTrailSurrogate(linear->latin1OrTwoByteChar(index + 1))) {
    char16_t pair[2] = {c, linear->latin1OrTwoByteChar(index + 1)};
    res = NewStringCopyN<CanGC>(cx, pair, 2);
    count = 2;
  } else {
    res = cx->staticStrings().hasUnit(c)
              ? static_cast<JSString*>(cx->staticStrings().getUnit(c))
              : NewStringCopyN<CanGC>(cx, &c, 1);
  }
  if (!res) {
    return IterStep::Error;
  }
  iter->setReservedSlot(ITERATOR_SLOT_NEXT_INDEX, Int32Value(index + count));
  value.setString(res);
  return IterStep::Value;
}

// The array through which `MapIteratorObject::next` or
// `SetIteratorObject::next` returns an entry. The engine requires it to be
// tenured.
static ArrayObject* EntryArray(JSContext* cx, bool isMap) {
  auto& data = js::night::NightData(cx);
  auto& entry = isMap ? data.mapEntry : data.setEntry;
  if (!entry.initialized()) {
    JSObject* obj = isMap ? MapIteratorObject::createResultPair(cx)
                          : SetIteratorObject::createResult(cx);
    if (!obj) {
      return nullptr;
    }
    entry.init(cx, obj);
  }
  return &entry->as<ArrayObject>();
}

// `MapIteratorNext`.
static IterStep MapStep(JSContext* cx, Handle<MapIteratorObject*> iter,
                        MutableHandleValue value,
                        NightArrayAllocCell* pairCell) {
  ArrayObject* entry = EntryArray(cx, true);
  if (!entry) {
    return IterStep::Error;
  }
  if (MapIteratorObject::next(iter, entry)) {
    value.setUndefined();
    return IterStep::Done;
  }
  int32_t kind =
      iter->getReservedSlot(MAP_SET_ITERATOR_SLOT_ITEM_KIND).toInt32();
  RootedValue key(cx, entry->getDenseElement(0));
  value.set(entry->getDenseElement(1));
  entry->setDenseElement(0, NullValue());
  entry->setDenseElement(1, NullValue());
  if (kind == ITEM_KIND_KEY) {
    value.set(key);
  } else if (kind == ITEM_KIND_KEY_AND_VALUE) {
    ArrayObject* pair = NewPair(cx, key, value, pairCell);
    if (!pair) {
      return IterStep::Error;
    }
    value.setObject(*pair);
  }
  return IterStep::Value;
}

// `SetIteratorNext`.
static IterStep SetStep(JSContext* cx, Handle<SetIteratorObject*> iter,
                        MutableHandleValue value,
                        NightArrayAllocCell* pairCell) {
  ArrayObject* entry = EntryArray(cx, false);
  if (!entry) {
    return IterStep::Error;
  }
  if (SetIteratorObject::next(iter, entry)) {
    value.setUndefined();
    return IterStep::Done;
  }
  int32_t kind =
      iter->getReservedSlot(MAP_SET_ITERATOR_SLOT_ITEM_KIND).toInt32();
  value.set(entry->getDenseElement(0));
  entry->setDenseElement(0, NullValue());
  if (kind == ITEM_KIND_KEY_AND_VALUE) {
    ArrayObject* pair = NewPair(cx, value, value, pairCell);
    if (!pair) {
      return IterStep::Error;
    }
    value.setObject(*pair);
  }
  return IterStep::Value;
}

// The name of `v`, a self-hosted function of the current realm, or null.
static PropertyName* SelfHostedName(JSContext* cx, const Value& v) {
  if (!v.isObject() || !v.toObject().is<JSFunction>()) {
    return nullptr;
  }
  JSFunction* fun = &v.toObject().as<JSFunction>();
  if (!fun->isSelfHostedBuiltin() || fun->realm() != cx->realm()) {
    return nullptr;
  }
  return GetClonedSelfHostedFunctionName(fun);
}

IterStep js::night::BuiltinIteratorStep(JSContext* cx, const Value& next,
                                        const Value& iter,
                                        MutableHandleValue value,
                                        NightArrayAllocCell* pairCell) {
  if (!iter.isObject()) {
    return IterStep::Miss;
  }
  JSObject* obj = &iter.toObject();
  const JSClass* clasp = obj->getClass();
  if (clasp == &ArrayIteratorObject::class_) {
    if (SelfHostedName(cx, next) == cx->names().ArrayIteratorNext) {
      Rooted<ArrayIteratorObject*> it(cx, &obj->as<ArrayIteratorObject>());
      return ArrayStep(cx, it, value, pairCell);
    }
  } else if (clasp == &StringIteratorObject::class_) {
    PropertyName* name = SelfHostedName(cx, next);
    if (name && StringEqualsAscii(name, "StringIteratorNext")) {
      Rooted<StringIteratorObject*> it(cx, &obj->as<StringIteratorObject>());
      return StringStep(cx, it, value);
    }
  } else if (obj->is<MapIteratorObject>()) {
    if (SelfHostedName(cx, next) == cx->names().MapIteratorNext) {
      Rooted<MapIteratorObject*> it(cx, &obj->as<MapIteratorObject>());
      return MapStep(cx, it, value, pairCell);
    }
  } else if (obj->is<SetIteratorObject>()) {
    if (SelfHostedName(cx, next) == cx->names().SetIteratorNext) {
      Rooted<SetIteratorObject*> it(cx, &obj->as<SetIteratorObject>());
      return SetStep(cx, it, value, pairCell);
    }
  }
  return IterStep::Miss;
}

// `CreateArrayIterator`.
static ArrayIteratorObject* NewIteratorOver(JSContext* cx, HandleObject arr,
                                            int32_t kind) {
  ArrayIteratorObject* iter = NewArrayIterator(cx);
  if (!iter) {
    return nullptr;
  }
  iter->setReservedSlot(ITERATOR_SLOT_TARGET, ObjectValue(*arr));
  iter->setReservedSlot(ITERATOR_SLOT_NEXT_INDEX, Int32Value(0));
  iter->setReservedSlot(ARRAY_ITERATOR_SLOT_ITEM_KIND, Int32Value(kind));
  return iter;
}

bool js::night::NewBuiltinIterator(JSContext* cx, HandleObject iterable,
                                   MutableHandleObject iter) {
  iter.set(nullptr);
  if (iterable->nonCCWRealm() != cx->realm()) {
    return true;
  }
  if (IsArrayWithDefaultIterator<MustBePacked::No>(iterable, cx) ||
      (iterable->is<ArgumentsObject>() &&
       !iterable->as<ArgumentsObject>().hasOverriddenIterator())) {
    iter.set(NewIteratorOver(cx, iterable, ITEM_KIND_VALUE));
  } else if (IsMapObjectWithDefaultIterator(iterable, cx)) {
    iter.set(MapIteratorObject::create(cx, iterable.as<MapObject>(),
                                       TableIteratorObject::Kind::Entries));
  } else if (IsSetObjectWithDefaultIterator(iterable, cx)) {
    iter.set(SetIteratorObject::create(cx, iterable.as<SetObject>(),
                                       TableIteratorObject::Kind::Values));
  } else {
    return true;
  }
  return !!iter;
}

bool js::night::CallIteratorBuiltin(JSContext* cx, const Value& callee,
                                    const Value& thisv, MutableHandleValue rval,
                                    bool* handled) {
  *handled = false;
  if (!thisv.isObject()) {
    return true;
  }
  if (thisv.toObject().is<ArrayObject>()) {
    PropertyName* name = SelfHostedName(cx, callee);
    if (!name) {
      return true;
    }
    int32_t kind;
    if (name == cx->names().dollar_ArrayValues_) {
      kind = ITEM_KIND_VALUE;
    } else if (StringEqualsAscii(name, "ArrayEntries")) {
      kind = ITEM_KIND_KEY_AND_VALUE;
    } else if (StringEqualsAscii(name, "ArrayKeys")) {
      kind = ITEM_KIND_KEY;
    } else {
      return true;
    }
    RootedObject arr(cx, &thisv.toObject());
    ArrayIteratorObject* iter = NewIteratorOver(cx, arr, kind);
    if (!iter) {
      return false;
    }
    rval.setObject(*iter);
    *handled = true;
    return CheckForInterrupt(cx);
  }
  RootedValue value(cx);
  IterStep step = BuiltinIteratorStep(cx, callee, thisv, &value);
  if (step == IterStep::Miss) {
    return true;
  }
  if (step == IterStep::Error) {
    return false;
  }
  PlainObject* result =
      CreateIterResultObject(cx, value, step == IterStep::Done);
  if (!result) {
    return false;
  }
  rval.setObject(*result);
  *handled = true;
  return CheckForInterrupt(cx);
}

#endif  // ENABLE_JS_NIGHTMONKEY
