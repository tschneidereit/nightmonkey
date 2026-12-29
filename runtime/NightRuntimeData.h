/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#ifndef night_runtime_NightRuntimeData_h
#define night_runtime_NightRuntimeData_h

#include <stddef.h>  // offsetof
#include <stdint.h>  // uint32_t

#include <vector>

#include "js/RootingAPI.h"  // JS::PersistentRooted
#include "js/TypeDecls.h"  // JSContext
#include "runtime/NightRegionShape.h"  // Night_regexLeaf*

namespace js::gc {
class AllocSite;
}  // namespace js::gc

namespace js {
namespace night {

// AOT-compiled regex matchers (Wasm functions compiled alongside the
// scripts). Published by night_runtime_install_env; consulted by
// irregexp::TryNightRegexMatch before the engine's own matcher runs. The
// matcher is called through a C function pointer whose value is a Wasm table
// index.
struct NightRegexEntry {
  const char16_t* pattern;
  uint32_t patternLen;
  uint32_t flags;
  // Wasm indirect-table indices of the per-encoding matchers; 0 = none.
  uint32_t latin1Idx;
  uint32_t twobyteIdx;
  uint32_t numRegisters;
  uint32_t pairCount;
};

// Status word an AOT-compiled regex matcher returns. These mirror
// v8::internal::RegExp::kInternalRegExpSuccess / kInternalRegExpFailure
// (irregexp/imported/regexp.h), which the matcher path deliberately does not
// include; static_asserts in irregexp/RegExpAPI.cpp pin them together.
inline constexpr int32_t kRegexMatcherSuccess = 1;
inline constexpr int32_t kRegexMatcherFailure = 0;

// The regex-leaf block (NightRegionShape.h's regexLeaf*): what MIR's
// regexp arm reads to run an AOT matcher itself for an exec/test that does
// not match. A row names the matchers of one RegExpShared, armed by the
// leaf (night_runtime_regexp_leaf) for a shared it found optimizable,
// neither global nor sticky; rows are zeroed with the movable caches.
struct NightRegexLeafRow {
  uint32_t shared;
  uint32_t latin1Idx;
  uint32_t twobyteIdx;
  uint32_t pad;
};
struct NightRegexLeafBlock {
  int32_t* btStack;
  uint32_t btElems;
  int32_t pairs[2 * Night_regexLeafMaxPairs];
  NightRegexLeafRow rows[Night_regexLeafRows];
};
static_assert(offsetof(NightRegexLeafBlock, btStack) == Night_regexLeafBtStackOff);
static_assert(offsetof(NightRegexLeafBlock, btElems) == Night_regexLeafBtElemsOff);
static_assert(offsetof(NightRegexLeafBlock, pairs) == Night_regexLeafPairsOff);
static_assert(offsetof(NightRegexLeafBlock, rows) == Night_regexLeafRowsOff);
static_assert(sizeof(NightRegexLeafRow) == Night_regexLeafRowBytes);

// Per-runtime AOT state.
struct NightRuntimeData {
  // AOT-compiled regex matcher table and shared backtrack scratch, published
  // once by night_runtime_install_env and consulted by
  // irregexp::TryNightRegexMatch. The table and scratch are heap-allocated once
  // and intentionally live for the runtime's lifetime (never freed).
  NightRegexEntry* regexTable = nullptr;
  uint32_t regexTableCount = 0;
  int32_t* regexBtStack = nullptr;
  uint32_t regexBtStackElems = 0;

  // Diagnostics: matches decided by an AOT matcher / fell back to the
  // bytecode interpreter (no matcher, or the matcher returned RETRY).
  uint64_t regexNightMatches = 0;
  uint64_t regexNightFallbacks = 0;

  NightRegexLeafBlock regexLeaf = {};

  // The allocation sites of the literal rows (NightAllocCell), by row, created
  // when a row is first filled. Nursery cells point to them, so they are never
  // freed.
  std::vector<js::gc::AllocSite*> literalSites;

  // The global that the compiled code runs in. GC callbacks and hooks need it,
  // since they may run in another realm or in none. Null once the runtime is
  // being destroyed, like `zone()`.
  JS::PersistentRooted<JSObject*> global;
  JS::Zone* zone() const {
    return global ? JS::GetObjectZone(global) : nullptr;
  }

  // The arrays through which `MapIteratorObject::next` and
  // `SetIteratorObject::next` return an entry, once made.
  JS::PersistentRooted<JSObject*> mapEntry;
  JS::PersistentRooted<JSObject*> setEntry;

  // MIR's element-add arm's table (Night_strlitElemAddOff).
  alignas(8) uint32_t elemAdd[Night_elemAddRows * Night_elemAddRowBytes / 4] = {};
  // The rows that follow it (Night_keyAtomRows), and whether any is filled.
  // They stay empty if no callback clears them before minor GCs.
  uint32_t keyAtoms[Night_keyAtomRows * Night_keyAtomRowBytes / 4] = {};
  bool keyAtomsFilled = false;
  bool canFillKeyAtoms = false;
};
static_assert(offsetof(NightRuntimeData, keyAtoms) ==
                  offsetof(NightRuntimeData, elemAdd) +
                      Night_elemAddRows * Night_elemAddRowBytes,
              "compiled code finds the key atoms behind the element-add table");

// The runtime's instance (runtime/NightRuntime.cpp's NightRuntimeState).
NightRuntimeData& NightData(JSContext* cx);

}  // namespace night
}  // namespace js

#endif /* night_runtime_NightRuntimeData_h */
