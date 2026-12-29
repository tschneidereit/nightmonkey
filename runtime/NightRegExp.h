/* -*- Mode: C++; tab-width: 2; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#ifndef night_runtime_NightRegExp_h
#define night_runtime_NightRegExp_h

#include "js/RootingAPI.h"
#include "js/TypeDecls.h"
#include "js/Value.h"
#include "vm/RegExpShared.h"

namespace js {

class RegExpObject;
class VectorMatchPairs;

// Collapsed AOT-matcher fast path for the RegExpMatcher (searcher=false) /
// RegExpSearcher (searcher=true) intrinsics; frame is the rooted AOT call
// frame [callee, this, regexp, string, lastIndex]. On *handled, the result
// has been written to frame[0]. *handled=false falls back to the native.
[[nodiscard]] bool NightRegExpBuiltinFast(JSContext* cx, JS::Value* frame,
                                          unsigned argc, bool searcher,
                                          bool* handled);

// Collapsed AOT fast path for the pristine RegExp.prototype.exec
// (forTest=false) / .test (forTest=true) callee-identity arm; frame is the
// rooted AOT call frame [callee, this(=regexp), string]. On *handled, the
// result (match array / null / boolean) is in frame[0]. test() allocates
// nothing on this path.
[[nodiscard]] bool NightRegExpExecTestFast(JSContext* cx, JS::Value* frame,
                                           bool forTest, bool* handled);

// The compiled exec/test arm's leaf (no GC): 1 with *out the result, 2 for a
// matching exec() (the caller builds the result), 0 to take the call. See
// the definition for what it decides.
int NightRegExpLeaf(JSContext* cx, const JS::Value& thisv,
                    const JS::Value& strv, bool forTest, JS::Value* out);

// The rest of a test() and of an exec() after compiled code ran a successful
// match itself (see the definitions).
bool NightRegExpMatched(JSContext* cx, JSObject* regexp, JSString* string);
[[nodiscard]] bool NightRegExpExecResult(JSContext* cx, JSObject* regexp,
                                         JSString* string,
                                         JS::MutableHandle<JS::Value> rval);

// Run String.prototype.replace, match or split (`kind`, a
// Night_regexpBuiltin* constant) on the call frame `[callee, this, args...]`
// if it is an ordinary call with a regexp. *handled=false to run the
// self-hosted code instead.
[[nodiscard]] bool NightRegExpBuiltin(JSContext* cx, uint32_t kind,
                                      const JS::Value* frame,
                                      JS::MutableHandle<JS::Value> rval,
                                      bool* handled);

// What MIR's regexp arm needs to run a match of `regexp`, which is optimizable,
// itself (no GC): where it is neither global nor sticky and its compiled shared
// has AOT matchers: its shared and the matchers' table indices (0 for an
// encoding without one). False otherwise.
bool NightRegExpLeafRow(JSContext* cx, RegExpObject* regexp, uint32_t* shared,
                        uint32_t* latin1Idx, uint32_t* twobyteIdx);

namespace night {
struct NightRegexEntry;
}

namespace irregexp {

// Try the AOT-compiled Wasm matcher for this RegExpShared (single match).
// Returns true and sets *out when the matcher decided the match; false to
// fall back to the ordinary irregexp path. Registered as the engine's
// regexpMatch hook, consulted from RegExpShared::execute (the funnel for
// Matcher/Searcher/Tester/BuiltinExec), so the whole jit-choice/interpreter
// layering is skipped on a hit.
bool TryNightRegexMatch(JSContext* cx, MutableHandleRegExpShared re,
                        Handle<JSLinearString*> input, size_t startIndex,
                        VectorMatchPairs* matches, bool latin1,
                        RegExpRunStatus* out);

// The AOT matcher entry for `re`, if it has one.
const js::night::NightRegexEntry* NightRegexEntryFor(JSContext* cx,
                                                     RegExpShared* re);

}  // namespace irregexp
}  // namespace js

#endif  // night_runtime_NightRegExp_h
