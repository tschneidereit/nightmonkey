/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

/*
 * The AOT regexp fast paths: the collapsed RegExpMatcher / RegExpSearcher /
 * RegExp.prototype.exec+test frames the AOT runtime calls instead of the
 * ordinary natives, and the AOT-compiled Wasm matcher divert that
 * RegExpShared::execute takes ahead of the irregexp jit/interpreter.
 */

#include "mozilla/ArrayUtils.h"     // mozilla::ArrayEqual
#include "mozilla/TextUtils.h"      // mozilla::IsAsciiDigit
#include "mozilla/PodOperations.h"  // mozilla::PodCopy

#include <algorithm>
#include <string.h>
#include <type_traits>
#include <utility>

#include "builtin/Array.h"
#include "builtin/RegExp.h"
#include "irregexp/imported/regexp-ast.h"  // StandardCharacterSet
#include "irregexp/imported/regexp-bytecodes-inl.h"
#include "irregexp/RegExpAPI.h"  // js::irregexp::kExternalMatcher*
#include "js/GCAPI.h"            // JS::AutoCheckCannotGC
#include "runtime/NightContext.h"
#include "runtime/NightRegExp.h"
#include "runtime/NightRegExpBytecodes.h"
#include "runtime/NightRuntimeData.h"
#include "util/StringBuilder.h"
#include "util/Text.h"
#include "util/Unicode.h"
#include "vm/ArrayObject.h"
#include "vm/GlobalObject.h"
#include "vm/Interpreter.h"
#include "vm/JSContext.h"
#include "vm/JSFunction.h"
#include "vm/MatchPairs.h"
#include "vm/RegExpObject.h"
#include "vm/RegExpShared.h"
#include "vm/RegExpStatics.h"
#include "vm/Runtime.h"
#include "vm/SelfHosting.h"
#include "vm/StringType.h"

#include "vm/JSObject-inl.h"
#include "vm/NativeObject-inl.h"
#include "vm/StringType-inl.h"

using namespace js;

namespace v8::internal::regexp {

#define NIGHT_CHECK_BC(name, opcode, size, operands)                       \
  static_assert(Bytecodes::ToByte(Bytecode::k##name) == opcode);           \
  static_assert(Bytecodes::Size(Bytecode::k##name) == size);               \
  static_assert(BytecodeOperands<Bytecode::k##name>::kCount == operands);
#define NIGHT_CHECK_OP(bc, name, type, offset)                             \
  static_assert(BytecodeOperands<Bytecode::k##bc>::Offset(                 \
                    BytecodeOperands<Bytecode::k##bc>::name) == offset);   \
  static_assert(BytecodeOperands<Bytecode::k##bc>::Type(                   \
                    BytecodeOperands<Bytecode::k##bc>::name) ==            \
                BytecodeOperandType::k##type);
NIGHT_REGEXP_BYTECODES(NIGHT_CHECK_BC, NIGHT_CHECK_OP)
#undef NIGHT_CHECK_BC
#undef NIGHT_CHECK_OP
static_assert(Bytecodes::kCount == NightRegExpBytecodeCount);

// The translator uses these values of the operand of `CheckSpecialClassRanges`.
static_assert(char(StandardCharacterSet::kWhitespace) == 's');
static_assert(char(StandardCharacterSet::kNotWhitespace) == 'S');
static_assert(char(StandardCharacterSet::kWord) == 'w');
static_assert(char(StandardCharacterSet::kNotWord) == 'W');
static_assert(char(StandardCharacterSet::kDigit) == 'd');
static_assert(char(StandardCharacterSet::kNotDigit) == 'D');
static_assert(char(StandardCharacterSet::kLineTerminator) == 'n');
static_assert(char(StandardCharacterSet::kNotLineTerminator) == '.');
static_assert(char(StandardCharacterSet::kEverything) == '*');

}  // namespace v8::internal::regexp

#ifdef ENABLE_JS_NIGHTMONKEY
// Copies a short run without `memory.copy`, which is a call to the host in
// Wasmtime.
template <typename T>
__attribute__((no_builtin("memcpy", "memmove"))) MOZ_NEVER_INLINE static void
CopyShortRun(T* to, const T* from, size_t length) {
  auto* dst = reinterpret_cast<uint8_t*>(to);
  auto* src = reinterpret_cast<const uint8_t*>(from);
  size_t bytes = length * sizeof(T);
  for (; bytes >= 8; bytes -= 8, dst += 8, src += 8) {
    __builtin_memcpy_inline(dst, src, 8);
  }
  if (bytes & 4) {
    __builtin_memcpy_inline(dst, src, 4);
    dst += 4;
    src += 4;
  }
  if (bytes & 2) {
    __builtin_memcpy_inline(dst, src, 2);
    dst += 2;
    src += 2;
  }
  if (bytes & 1) {
    *dst = *src;
  }
}

template <typename CharT>
static void CopyRun(CharT* to, const CharT* from, size_t length) {
  constexpr size_t kMaxShortRun = 256;
  if (length <= kMaxShortRun) {
    CopyShortRun(to, from, length);
  } else {
    mozilla::PodCopy(to, from, length);
  }
}

// As `NewDependentString`, but cheaper for short strings.
static JSLinearString* NewMatchString(JSContext* cx,
                                      Handle<JSLinearString*> input,
                                      size_t start, size_t length) {
  // The engine has static strings for lengths up to 2.
  if (length > 2 && length < input->length() && input->hasLatin1Chars() &&
      JSInlineString::lengthFits<Latin1Char>(length)) {
    Latin1Char* storage;
    JSInlineString* str = AllocateInlineString<CanGC>(cx, length, &storage,
                                                      gc::Heap::Default);
    if (!str) {
      return nullptr;
    }
    JS::AutoCheckCannotGC nogc;
    CopyShortRun(storage, input->latin1Chars(nogc) + start, length);
    return str;
  }
  return NewDependentString(cx, input, start, length);
}

// As `CreateRegExpMatchResult`, but cheaper for a regexp without named groups
// or indices.
static bool CreateMatchResult(JSContext* cx, HandleRegExpShared shared,
                              Handle<JSLinearString*> input,
                              const VectorMatchPairs& matches,
                              MutableHandle<Value> rval) {
  if (shared->hasIndices() || shared->numNamedCaptures() > 0) {
    return CreateRegExpMatchResult(cx, shared, input, matches, rval);
  }
  Rooted<SharedShape*> shape(
      cx, cx->global()->regExpRealm().getOrCreateMatchResultShape(
              cx, RegExpRealm::ResultShapeKind::Normal));
  if (!shape) {
    return false;
  }
  uint32_t length = uint32_t(matches.length());
  Rooted<ArrayObject*> array(
      cx, NewDenseFullyAllocatedArrayWithShape(cx, length, shape));
  if (!array) {
    return false;
  }
  for (uint32_t i = 0; i < length; i++) {
    Value element;
    if (!matches[i].isUndefined()) {
      JSLinearString* str = NewMatchString(cx, input, size_t(matches[i].start),
                                           matches[i].length());
      if (!str) {
        return false;
      }
      element = StringValue(str);
    }
    array->setDenseInitializedLength(i + 1);
    array->initDenseElement(i, element);
  }
  array->initSlot(RegExpRealm::MatchResultObjectIndexSlot,
                  Int32Value(matches[0].start));
  array->initSlot(RegExpRealm::MatchResultObjectInputSlot, StringValue(input));
  rval.setObject(*array);
  return true;
}

// Call the AOT matcher at `funcIdx` for `input`'s encoding.
static int32_t RunMatcher(js::night::NightRuntimeData& aot, uint32_t funcIdx,
                          JSLinearString* input, size_t start,
                          int32_t* pairs) {
  // A Wasm C function pointer IS an indirect-table index; the matcher was
  // emitted with exactly this all-i32 signature.
  using RegexFn =
      int32_t (*)(const void* input, int32_t lengthChars, int32_t start,
                  int32_t* outputRegs, int32_t* btStack, int32_t btStackElems);
  auto fn = reinterpret_cast<RegexFn>(uintptr_t(funcIdx));
  JS::AutoCheckCannotGC nogc;
  const void* chars =
      input->hasLatin1Chars()
          ? static_cast<const void*>(input->latin1Chars(nogc))
          : static_cast<const void*>(input->twoByteChars(nogc));
  return fn(chars, int32_t(input->length()), int32_t(start), pairs,
            aot.regexBtStack, int32_t(aot.regexBtStackElems));
}

/*
 * Run a compiled shared's match: by its AOT matcher or, for an atom without
 * one, by the engine's own atom matcher (a plain string search, no GC). False
 * to fall back (no matcher, or the matcher gave up).
 */
static bool NightMatch(JSContext* cx, MutableHandleRegExpShared shared,
                       Handle<JSLinearString*> input, size_t start,
                       VectorMatchPairs* matches, RegExpRunStatus* status) {
  if (irregexp::TryNightRegexMatch(cx, shared, input, start, matches,
                                   input->hasLatin1Chars(), status)) {
    return true;
  }
  if (shared->kind() == RegExpShared::Kind::Atom) {
    *status = RegExpShared::executeAtom(shared, input, start, matches);
    return true;
  }
  MOZ_ASSERT(shared->kind() == RegExpShared::Kind::RegExp);
  return false;
}

static bool StringHasDollar(JSLinearString* str) {
  JS::AutoCheckCannotGC nogc;
  size_t length = str->length();
  if (str->hasLatin1Chars()) {
    return memchr(str->latin1Chars(nogc), '$', length) != nullptr;
  }
  const char16_t* chars = str->twoByteChars(nogc);
  return std::find(chars, chars + length, u'$') != chars + length;
}

/*
 * Collapsed AOT fast path for the RegExpMatcher/RegExpSearcher intrinsics,
 * called from the AOT runtime's native dispatch with the rooted call frame
 * `[callee, this, regexp, string, lastIndex]`. When the shared has an
 * AOT-compiled wasm matcher, this performs the whole
 * Matcher/Impl/ExecuteRegExp/Impl/execute stack in one frame: matcher call,
 * statics update, result creation. Sets *handled=false (returning true) to
 * fall back to the ordinary native for anything unusual: unparsed/atom
 * shared (the first call per regex compiles via the generic path), no
 * matcher for the encoding, matcher RETRY, or unexpected argument shapes.
 */
bool js::NightRegExpBuiltinFast(JSContext* cx, Value* frame, unsigned argc,
                                bool searcher, bool* handled) {
  *handled = false;
  if (argc != 3 || !frame[2].isObject() ||
      !frame[2].toObject().is<RegExpObject>() || !frame[3].isString() ||
      !frame[4].isInt32()) {
    return true;
  }
  Rooted<RegExpObject*> reobj(cx, &frame[2].toObject().as<RegExpObject>());
  RootedRegExpShared shared(cx, RegExpObject::getShared(cx, reobj));
  if (!shared) {
    return false;
  }
  // Fully-compiled regexps and atoms only: pairCount / named captures /
  // the groups template are set during compilation, and
  // CreateRegExpMatchResult needs them. The first execution per regex runs
  // the generic path and compiles.
  if (shared->kind() == RegExpShared::Kind::Unparsed) {
    return true;
  }
  int32_t lastIndex = frame[4].toInt32();
  RootedString string(cx, frame[3].toString());
  Rooted<JSLinearString*> input(cx, string->ensureLinear(cx));
  if (!input) {
    return false;
  }
  if (lastIndex < 0 || size_t(lastIndex) > input->length()) {
    return true;
  }
  VectorMatchPairs matches;
  if (!matches.externalAllocOrExpandArray(shared->pairCount())) {
    ReportOutOfMemory(cx);
    return false;
  }
#  ifdef DEBUG
  if (searcher) {
    cx->regExpSearcherLastLimit = RegExpSearcherLastLimitSentinel;
  }
#  endif
  RegExpRunStatus status;
  if (!NightMatch(cx, &shared, input, size_t(lastIndex), &matches, &status)) {
    return true;
  }
  if (status == RegExpRunStatus::Success) {
    RegExpStatics* res = GlobalObject::getRegExpStatics(cx, cx->global());
    if (!res) {
      return false;
    }
    res->updateLazily(cx, input, shared, size_t(lastIndex));
  }
  if (searcher) {
    int32_t result = status == RegExpRunStatus::Success
                         ? CreateRegExpSearchResult(cx, matches)
                         : -1;
    frame[0] = Int32Value(result);
  } else if (status == RegExpRunStatus::Success_NotFound) {
    frame[0] = NullValue();
  } else {
    RootedValue rv(cx);
    if (!CreateMatchResult(cx, shared, input, matches, &rv)) {
      return false;
    }
    frame[0] = rv;
  }
  *handled = true;
  return true;
}

/*
 * Collapsed AOT fast path for the pristine RegExp.prototype.exec/.test
 * callee-identity arm in the AOT runtime's generic call helper. The frame is
 * the rooted AOT call frame `[callee, this(=regexp), string]`; the caller has
 * already proved `this` an optimizable RegExpObject with (for global/sticky)
 * a non-negative int32 lastIndex, and the string argument. Mirrors
 * RegExpBuiltinExec{Match,Test}FromJit exactly: lastIndex read/reset/update
 * for global/sticky, statics update (lazily) on success, null/false vs match
 * result. test() allocates NOTHING on this path (no result object, no
 * dependent strings, lazy statics). *handled=false falls back to the
 * FromJit path (first call per regex compiles there; RETRY likewise).
 */
bool js::NightRegExpExecTestFast(JSContext* cx, Value* frame, bool forTest,
                                 bool* handled) {
  *handled = false;
  Rooted<RegExpObject*> reobj(cx, &frame[1].toObject().as<RegExpObject>());
  RootedRegExpShared shared(cx, RegExpObject::getShared(cx, reobj));
  if (!shared) {
    return false;
  }
  if (shared->kind() == RegExpShared::Kind::Unparsed) {
    return true;
  }
  RootedString string(cx, frame[2].toString());
  bool globalOrSticky = reobj->isGlobalOrSticky();
  int32_t lastIndex = 0;
  if (globalOrSticky) {
    Value li = reobj->getLastIndex();
    if (!li.isInt32() || li.toInt32() < 0) {
      return true;
    }
    lastIndex = li.toInt32();
    if (size_t(lastIndex) > string->length()) {
      if (!SetLastIndex<false>(cx, reobj, 0)) {
        return false;
      }
      frame[0] = forTest ? BooleanValue(false) : NullValue();
      *handled = true;
      return true;
    }
  }
  Rooted<JSLinearString*> input(cx, string->ensureLinear(cx));
  if (!input) {
    return false;
  }
  // Mirror ExecuteRegExp: the statics object is (lazily) created before
  // execution, so an OOM there errors identically.
  RegExpStatics* res = GlobalObject::getRegExpStatics(cx, cx->global());
  if (!res) {
    return false;
  }
  VectorMatchPairs matches;
  if (!matches.externalAllocOrExpandArray(shared->pairCount())) {
    ReportOutOfMemory(cx);
    return false;
  }
  RegExpRunStatus status;
  // The match the compiled call's leaf just ran for this exec(), if it is
  // this one's: its pairs, not a second run of the matcher.
  nightrt::NightLeafMatch& leaf = nightrt::NightStateOf(cx)->leafMatch;
  if (leaf.pairCount != 0 && leaf.shared == shared && leaf.input == input &&
      leaf.start == uint32_t(lastIndex) &&
      leaf.pairCount == matches.pairCount() &&
      leaf.gcNumber == cx->runtime()->gc.gcNumber()) {
    CopyShortRun(matches.pairsRaw(), leaf.pairs, 2 * leaf.pairCount);
    leaf.pairCount = 0;
    status = RegExpRunStatus::Success;
  } else if (!NightMatch(cx, &shared, input, size_t(lastIndex), &matches,
                         &status)) {
    return true;
  }
  if (status == RegExpRunStatus::Success) {
    res->updateLazily(cx, input, shared, size_t(lastIndex));
    if (globalOrSticky && !SetLastIndex<false>(cx, reobj, matches[0].limit)) {
      return false;
    }
    if (forTest) {
      frame[0] = BooleanValue(true);
    } else {
      RootedValue rv(cx);
      if (!CreateMatchResult(cx, shared, input, matches, &rv)) {
        return false;
      }
      frame[0] = rv;
    }
  } else {
    if (globalOrSticky && !SetLastIndex<false>(cx, reobj, 0)) {
      return false;
    }
    frame[0] = forTest ? BooleanValue(false) : NullValue();
  }
  *handled = true;
  return true;
}

// Keep the pairs of a match from position `start` for NightRegExpExecTestFast.
static void SaveLeafMatch(JSContext* cx, RegExpShared* shared,
                          JSLinearString* input, uint32_t start,
                          const int32_t* pairs, size_t pairCount) {
  nightrt::NightLeafMatch& leaf = nightrt::NightStateOf(cx)->leafMatch;
  leaf.shared = shared;
  leaf.input = input;
  leaf.start = start;
  leaf.gcNumber = cx->runtime()->gc.gcNumber();
  leaf.pairCount = uint32_t(pairCount);
  CopyShortRun(leaf.pairs, pairs, 2 * pairCount);
}

/*
 * The compiled call's RegExp.prototype.exec/.test arm: a leaf (no GC, no
 * rooting) that decides the call without a frame when it can. `thisv` must be
 * an optimizable RegExpObject with a compiled shared (an atom, or a regexp with
 * an AOT matcher) and, if it is global or sticky, an int32 lastIndex that isn't
 * negative. `strv` must be a linear string. Returns
 * - 1 with the result in `out`, for a failed match (null or false) and a successful
 *   test() (true). The statics and lastIndex are updated.
 * - 2 for a successful exec(). The caller's generic path makes the result object
 *   from the pairs kept in the context's NightLeafMatch, and updates them.
 * - 0 if any of these conditions doesn't hold.
 */
int js::NightRegExpLeaf(JSContext* cx, const Value& thisv, const Value& strv,
                        bool forTest, Value* out) {
  JS::AutoCheckCannotGC nogc;
  if (!thisv.isObject() || !strv.isString() ||
      !IsOptimizableRegExpObject(&thisv.toObject(), cx)) {
    return 0;
  }
  RegExpObject* reobj = &thisv.toObject().as<RegExpObject>();
  bool globalOrSticky = reobj->isGlobalOrSticky();
  Value li = reobj->getLastIndex();
  if (globalOrSticky ? !li.isInt32() || li.toInt32() < 0 : !li.isNumber()) {
    return 0;
  }
  if (!reobj->hasShared()) {
    return 0;
  }
  RegExpShared* shared = reobj->getShared();
  if (shared->kind() == RegExpShared::Kind::Unparsed ||
      !strv.toString()->isLinear()) {
    return 0;
  }
  RegExpStatics* res = cx->global()->regExpRealm().regExpStatics.get();
  if (!res) {
    return 0;
  }
  JSLinearString* input = &strv.toString()->asLinear();
  size_t start = globalOrSticky ? size_t(li.toInt32()) : 0;
  if (start > input->length()) {
    reobj->zeroLastIndex(cx);
    *out = forTest ? BooleanValue(false) : NullValue();
    return 1;
  }
  VectorMatchPairs matches;
  if (!matches.externalAllocOrExpandArray(shared->pairCount())) {
    return 0;
  }
  RegExpRunStatus status;
  if (!NightMatch(cx,
                  JS::MutableHandle<RegExpShared*>::fromMarkedLocation(&shared),
                  JS::Handle<JSLinearString*>::fromMarkedLocation(&input),
                  start, &matches, &status)) {
    return 0;
  }
  if (status == RegExpRunStatus::Success_NotFound) {
    if (globalOrSticky) {
      reobj->zeroLastIndex(cx);
    }
    *out = forTest ? BooleanValue(false) : NullValue();
    return 1;
  }
  if (!forTest) {
    // The generic path builds the result (it allocates).
    if (matches.pairCount() <= nightrt::NightLeafMatch::kMaxPairs) {
      SaveLeafMatch(cx, shared, input, uint32_t(start), matches.pairsRaw(),
                    matches.pairCount());
    }
    return 2;
  }
  res->updateLazily(cx, input, shared, start);
  if (globalOrSticky) {
    reobj->setLastIndex(cx, matches[0].limit);
  }
  *out = BooleanValue(true);
  return 1;
}

// The start of the match that compiled code ran for `regexp`.
static size_t MatchStart(RegExpObject* regexp) {
  return regexp->isGlobalOrSticky() ? size_t(regexp->getLastIndex().toInt32())
                                    : 0;
}

/*
 * The rest of a test() for a match that compiled code has already run,
 * successfully, into the regex-leaf block. The caller has checked all that
 * NightRegExpLeaf does. Returns false if nothing was done, because there is no
 * statics object yet.
 */
bool js::NightRegExpMatched(JSContext* cx, JSObject* regexp,
                            JSString* string) {
  JS::AutoCheckCannotGC nogc;
  RegExpObject* reobj = &regexp->as<RegExpObject>();
  RegExpStatics* res = cx->global()->regExpRealm().regExpStatics.get();
  if (!res) {
    return false;
  }
  res->updateLazily(cx, &string->asLinear(), reobj->getShared(),
                    MatchStart(reobj));
  if (reobj->isGlobalOrSticky()) {
    reobj->setLastIndex(cx, night::NightData(cx).regexLeaf.pairs[1]);
  }
  return true;
}

// The same for an exec(). Makes the result object. Returns false with an
// exception pending.
bool js::NightRegExpExecResult(JSContext* cx, JSObject* regexp,
                               JSString* string, MutableHandle<Value> rval) {
  Rooted<RegExpObject*> reobj(cx, &regexp->as<RegExpObject>());
  RootedRegExpShared shared(cx, reobj->getShared());
  Rooted<JSLinearString*> input(cx, &string->asLinear());
  VectorMatchPairs matches;
  if (!matches.externalAllocOrExpandArray(shared->pairCount())) {
    ReportOutOfMemory(cx);
    return false;
  }
  CopyShortRun(matches.pairsRaw(), night::NightData(cx).regexLeaf.pairs,
               2 * shared->pairCount());
  RegExpStatics* res = GlobalObject::getRegExpStatics(cx, cx->global());
  if (!res) {
    return false;
  }
  res->updateLazily(cx, input, shared, MatchStart(reobj));
  if (reobj->isGlobalOrSticky()) {
    reobj->setLastIndex(cx, matches[0].limit);
  }
  return CreateMatchResult(cx, shared, input, matches, rval);
}

namespace {

// Runs one optimizable regexp repeatedly against one string.
class MOZ_STACK_CLASS RegExpRunner {
  JSContext* cx_;
  Rooted<RegExpObject*> regexp_;
  RootedRegExpShared shared_;
  Rooted<JSLinearString*> input_;
  RegExpStatics* statics_ = nullptr;
  VectorMatchPairs matches_;
  // The AOT matcher for the input's encoding, or 0.
  uint32_t matcher_ = 0;
  // The start index of the last successful match, for the statics.
  size_t lastMatchStart_ = 0;
  bool staticsPending_ = false;

  RegExpRunStatus succeed(size_t start) {
    lastMatchStart_ = start;
    staticsPending_ = true;
    return RegExpRunStatus::Success;
  }

 public:
  explicit RegExpRunner(JSContext* cx)
      : cx_(cx), regexp_(cx), shared_(cx), input_(cx) {}

  bool init(RegExpObject* regexp, JSString* string) {
    regexp_ = regexp;
    input_ = string->ensureLinear(cx_);
    if (!input_) {
      return false;
    }
    shared_ = RegExpObject::getShared(cx_, regexp_);
    if (!shared_) {
      return false;
    }
    if (shared_->kind() == RegExpShared::Kind::Unparsed &&
        !RegExpShared::compileIfNecessary(cx_, &shared_, input_,
                                          RegExpShared::CodeKind::Any)) {
      return false;
    }
    statics_ = GlobalObject::getRegExpStatics(cx_, cx_->global());
    if (!statics_) {
      return false;
    }
    if (!matches_.externalAllocOrExpandArray(shared_->pairCount())) {
      ReportOutOfMemory(cx_);
      return false;
    }
    const night::NightRegexEntry* entry =
        irregexp::NightRegexEntryFor(cx_, shared_);
    if (entry && entry->pairCount == shared_->pairCount()) {
      matcher_ =
          input_->hasLatin1Chars() ? entry->latin1Idx : entry->twobyteIdx;
    }
    return true;
  }

  Handle<RegExpObject*> regexp() const { return regexp_; }
  HandleRegExpShared shared() const { return shared_; }
  Handle<JSLinearString*> input() const { return input_; }
  const VectorMatchPairs& matches() const { return matches_; }
  const MatchPair& pair() const { return matches_[0]; }

  RegExpRunStatus match(size_t start) {
    if (matcher_) {
      int32_t status = RunMatcher(night::NightData(cx_), matcher_, input_,
                                  start, matches_.pairsRaw());
      if (status == night::kRegexMatcherFailure) {
        return RegExpRunStatus::Success_NotFound;
      }
      if (status == night::kRegexMatcherSuccess) {
        return succeed(start);
      }
      // The matcher gave up.
    }
    RegExpRunStatus status =
        RegExpShared::execute(cx_, &shared_, input_, start, &matches_);
    return status == RegExpRunStatus::Success ? succeed(start) : status;
  }

  // Update the statics as the last successful match does. Needed before JS can
  // run.
  void publishStatics() {
    if (staticsPending_) {
      statics_->updateLazily(cx_, input_, shared_, lastMatchStart_);
      staticsPending_ = false;
    }
  }

  // The index at which to continue after an empty match at `index`.
  size_t advance(size_t index) const {
    if (shared_->unicode() || shared_->unicodeSets()) {
      if (index + 1 < input_->length() &&
          unicode::IsLeadSurrogate(input_->latin1OrTwoByteChar(index)) &&
          unicode::IsTrailSurrogate(input_->latin1OrTwoByteChar(index + 1))) {
        return index + 2;
      }
    }
    return index + 1;
  }
};

struct MatchRange {
  uint32_t start;
  uint32_t limit;
};
using MatchRangeVector = js::Vector<MatchRange, 32, SystemAllocPolicy>;

}  // namespace

// Append the ranges of all matches of a global regexp.
static bool CollectMatches(JSContext* cx, RegExpRunner& runner,
                           MatchRangeVector& ranges) {
  size_t length = runner.input()->length();
  size_t index = 0;
  while (index <= length) {
    RegExpRunStatus status = runner.match(index);
    if (status == RegExpRunStatus::Error) {
      return false;
    }
    if (status == RegExpRunStatus::Success_NotFound) {
      break;
    }
    const MatchPair& pair = runner.pair();
    if (!ranges.emplaceBack(
            MatchRange{uint32_t(pair.start), uint32_t(pair.limit)})) {
      ReportOutOfMemory(cx);
      return false;
    }
    index = pair.start == pair.limit ? runner.advance(pair.limit)
                                     : size_t(pair.limit);
  }
  return true;
}

template <typename CharT>
static CharT* AppendRun(CharT* to, JSLinearString* from, size_t start,
                        size_t length, const JS::AutoCheckCannotGC& nogc) {
  if constexpr (std::is_same_v<CharT, char16_t>) {
    if (from->hasLatin1Chars()) {
      CopyAndInflateChars(to, from->latin1Chars(nogc) + start, length);
      return to + length;
    }
  }
  CopyRun(to, from->chars<CharT>(nogc) + start, length);
  return to + length;
}

// `input` with `replacement` in place of each range, which gives `total`
// characters.
template <typename CharT>
static JSString* ReplaceRanges(JSContext* cx, Handle<JSLinearString*> input,
                               const MatchRangeVector& ranges,
                               Handle<JSLinearString*> replacement,
                               size_t total) {
  auto fill = [&](CharT* to) {
    JS::AutoCheckCannotGC nogc;
    size_t next = 0;
    for (const MatchRange& r : ranges) {
      to = AppendRun(to, input, next, r.start - next, nogc);
      to = AppendRun(to, replacement, 0, replacement->length(), nogc);
      next = r.limit;
    }
    AppendRun(to, input, next, input->length() - next, nogc);
  };
  if (JSInlineString::lengthFits<CharT>(total)) {
    CharT* storage;
    JSInlineString* str =
        AllocateInlineString<CanGC>(cx, total, &storage, gc::Heap::Default);
    if (str) {
      fill(storage);
    }
    return str;
  }
  auto chars = cx->make_pod_arena_array<CharT>(js::StringBufferArena, total);
  if (!chars) {
    return nullptr;
  }
  fill(chars.get());
  return NewStringDontDeflate<CanGC>(cx, std::move(chars), total);
}

static JSString* ReplaceRanges(JSContext* cx, Handle<JSLinearString*> input,
                               const MatchRangeVector& ranges,
                               Handle<JSLinearString*> replacement) {
  // Build a rope for a single match in a long string.
  constexpr size_t kMinRopeLength = 1024;
  size_t length = input->length();
  if (ranges.length() == 1 && length >= kMinRopeLength) {
    Rooted<JSString*> result(
        cx, NewDependentString(cx, input, 0, ranges[0].start));
    if (!result) {
      return nullptr;
    }
    result = ConcatStrings<CanGC>(cx, result, replacement);
    if (!result) {
      return nullptr;
    }
    Rooted<JSString*> tail(cx, NewDependentString(cx, input, ranges[0].limit,
                                                  length - ranges[0].limit));
    if (!tail) {
      return nullptr;
    }
    return ConcatStrings<CanGC>(cx, result, tail);
  }

  uint64_t total = length + uint64_t(ranges.length()) * replacement->length();
  for (const MatchRange& r : ranges) {
    total -= r.limit - r.start;
  }
  if (total > JSString::MAX_LENGTH) {
    ReportAllocationOverflow(cx);
    return nullptr;
  }
  if (total == 0) {
    return cx->emptyString();
  }
  return input->hasLatin1Chars() && replacement->hasLatin1Chars()
             ? ReplaceRanges<Latin1Char>(cx, input, ranges, replacement,
                                         size_t(total))
             : ReplaceRanges<char16_t>(cx, input, ranges, replacement,
                                       size_t(total));
}

// string.replace(regexp, ...), where `append(sb)` appends the replacement of
// the runner's last match.
template <typename Append>
static bool ReplaceMatches(JSContext* cx, RegExpRunner& runner,
                           Handle<JSString*> string, Append&& append,
                           MutableHandle<Value> rval) {
  bool global = runner.shared()->global();
  if (global) {
    runner.regexp()->zeroLastIndex(cx);
  }
  Handle<JSLinearString*> input = runner.input();
  size_t length = input->length();
  JSStringBuilder sb(cx);
  size_t next = 0;
  bool found = false;
  for (size_t index = 0; index <= length;) {
    RegExpRunStatus status = runner.match(index);
    if (status == RegExpRunStatus::Error) {
      return false;
    }
    if (status == RegExpRunStatus::Success_NotFound) {
      break;
    }
    size_t start = size_t(runner.pair().start);
    size_t limit = size_t(runner.pair().limit);
    if (!sb.appendSubstring(input, next, start - next) || !append(sb)) {
      return false;
    }
    if (sb.length() > JSString::MAX_LENGTH) {
      ReportAllocationOverflow(cx);
      return false;
    }
    found = true;
    next = limit;
    if (!global) {
      break;
    }
    index = start == limit ? runner.advance(limit) : limit;
  }
  if (!found) {
    rval.setString(string);
    return true;
  }
  if (!sb.appendSubstring(input, next, length - next)) {
    return false;
  }
  JSLinearString* str = sb.finishString();
  if (!str) {
    return false;
  }
  rval.setString(str);
  return true;
}

// Append the result of calling `replacer` for the runner's last match. The
// regexp has no named groups.
static bool AppendReplacerResult(JSContext* cx, RegExpRunner& runner,
                                 Handle<JSString*> string,
                                 Handle<Value> replacer, StringBuilder& sb) {
  size_t numPairs = runner.matches().length();
  InvokeArgs args(cx);
  if (!args.init(cx, numPairs + 2)) {
    return false;
  }
  for (size_t i = 0; i < numPairs; i++) {
    const MatchPair& pair = runner.matches()[i];
    if (!pair.isUndefined()) {
      JSLinearString* str = NewMatchString(cx, runner.input(),
                                           size_t(pair.start), pair.length());
      if (!str) {
        return false;
      }
      args[i].setString(str);
    }
  }
  args[numPairs].setInt32(runner.pair().start);
  args[numPairs + 1].setString(string);
  // The function can read the statics and use this runner's regexp.
  runner.publishStatics();
  Rooted<Value> result(cx);
  if (!Call(cx, replacer, UndefinedHandleValue, args, &result)) {
    return false;
  }
  JSString* str = ToString<CanGC>(cx, result);
  return str && sb.append(str);
}

namespace {

// A replacement string with `$` substitutions, for a regexp without named
// groups.
class MOZ_STACK_CLASS Substitution {
  enum class Kind : uint8_t { Literal, Capture, Prefix, Suffix };
  struct Part {
    Kind kind;
    // A literal's position in the replacement, or the number of a capture.
    uint32_t start;
    uint32_t length;
  };

  Handle<JSLinearString*> replacement_;
  js::Vector<Part, 16, SystemAllocPolicy> parts_;

  template <typename CharT>
  bool parse(const CharT* chars, uint32_t numCaptures);

 public:
  explicit Substitution(Handle<JSLinearString*> replacement)
      : replacement_(replacement) {}

  bool init(JSContext* cx, uint32_t numCaptures) {
    JS::AutoCheckCannotGC nogc;
    bool ok = replacement_->hasLatin1Chars()
                  ? parse(replacement_->latin1Chars(nogc), numCaptures)
                  : parse(replacement_->twoByteChars(nogc), numCaptures);
    if (!ok) {
      ReportOutOfMemory(cx);
    }
    return ok;
  }

  // Append the replacement of the runner's last match.
  bool append(const RegExpRunner& runner, StringBuilder& sb) const {
    JSLinearString* input = runner.input();
    for (const Part& part : parts_) {
      bool ok = true;
      switch (part.kind) {
        case Kind::Literal:
          ok = sb.appendSubstring(replacement_, part.start, part.length);
          break;
        case Kind::Capture: {
          const MatchPair& pair = runner.matches()[part.start];
          if (!pair.isUndefined()) {
            ok = sb.appendSubstring(input, size_t(pair.start), pair.length());
          }
          break;
        }
        case Kind::Prefix:
          ok = sb.appendSubstring(input, 0, size_t(runner.pair().start));
          break;
        case Kind::Suffix: {
          size_t limit = size_t(runner.pair().limit);
          ok = sb.appendSubstring(input, limit, input->length() - limit);
          break;
        }
      }
      if (!ok) {
        return false;
      }
    }
    return true;
  }
};

}  // namespace

// Split the replacement at its substitutions. As `InterpretDollar` in the
// engine.
template <typename CharT>
bool Substitution::parse(const CharT* chars, uint32_t numCaptures) {
  // Substitutions only refer to the first 99 captures.
  numCaptures = std::min<uint32_t>(numCaptures, 99);
  uint32_t length = uint32_t(replacement_->length());
  uint32_t literal = 0;
  auto add = [&](uint32_t at, uint32_t end, Part part) {
    if (at > literal &&
        !parts_.append(Part{Kind::Literal, literal, at - literal})) {
      return false;
    }
    literal = end;
    return parts_.append(part);
  };
  for (uint32_t i = 0; i + 1 < length; i++) {
    if (chars[i] != '$') {
      continue;
    }
    char16_t c = chars[i + 1];
    uint32_t end = i + 2;
    Part part{Kind::Capture, 0, 0};
    if (mozilla::IsAsciiDigit(c)) {
      part.start = c - '0';
      if (part.start > numCaptures) {
        continue;
      }
      if (end < length && mozilla::IsAsciiDigit(chars[end])) {
        uint32_t two = part.start * 10 + (chars[end] - '0');
        if (two <= numCaptures) {
          part.start = two;
          end++;
        }
      }
      if (part.start == 0) {
        continue;
      }
    } else if (c == '$') {
      part = Part{Kind::Literal, i, 1};
    } else if (c == '`') {
      part.kind = Kind::Prefix;
    } else if (c == '\'') {
      part.kind = Kind::Suffix;
    } else if (c != '&') {
      continue;
    }
    if (!add(i, end, part)) {
      return false;
    }
    i = end - 1;
  }
  return literal == length ||
         parts_.append(Part{Kind::Literal, literal, length - literal});
}

// string.replace(regexp, replacement), for a replacement string without `$`
// substitutions. As `RegExpGlobalReplaceOptSimple` and
// `RegExpLocalReplaceOptSimple`.
static bool RegExpReplaceString(JSContext* cx, RegExpRunner& runner,
                                Handle<JSString*> string,
                                Handle<JSLinearString*> replacement,
                                MutableHandle<Value> rval) {
  MatchRangeVector ranges;
  if (runner.shared()->global()) {
    runner.regexp()->zeroLastIndex(cx);
    if (!CollectMatches(cx, runner, ranges)) {
      return false;
    }
  } else {
    RegExpRunStatus status = runner.match(0);
    if (status == RegExpRunStatus::Error) {
      return false;
    }
    if (status == RegExpRunStatus::Success &&
        !ranges.emplaceBack(MatchRange{uint32_t(runner.pair().start),
                                       uint32_t(runner.pair().limit)})) {
      ReportOutOfMemory(cx);
      return false;
    }
  }
  if (ranges.empty()) {
    rval.setString(string);
    return true;
  }
  JSString* result = ReplaceRanges(cx, runner.input(), ranges, replacement);
  if (!result) {
    return false;
  }
  rval.setString(result);
  return true;
}

// string.match(regexp). As `RegExpMatch`'s optimized paths.
static bool RegExpMatchString(JSContext* cx, RegExpRunner& runner,
                              Handle<JSString*> string,
                              MutableHandle<Value> rval) {
  if (!runner.shared()->global()) {
    RegExpRunStatus status = runner.match(0);
    if (status == RegExpRunStatus::Error) {
      return false;
    }
    if (status == RegExpRunStatus::Success_NotFound) {
      rval.setNull();
      return true;
    }
    return CreateMatchResult(cx, runner.shared(), runner.input(),
                             runner.matches(), rval);
  }
  runner.regexp()->zeroLastIndex(cx);
  MatchRangeVector ranges;
  if (!CollectMatches(cx, runner, ranges)) {
    return false;
  }
  if (ranges.empty()) {
    rval.setNull();
    return true;
  }
  Rooted<ArrayObject*> array(
      cx, NewDenseFullyAllocatedArray(cx, uint32_t(ranges.length())));
  if (!array) {
    return false;
  }
  for (size_t i = 0; i < ranges.length(); i++) {
    JSLinearString* str =
        NewMatchString(cx, runner.input(), ranges[i].start,
                       ranges[i].limit - ranges[i].start);
    if (!str) {
      return false;
    }
    array->setDenseInitializedLength(uint32_t(i + 1));
    array->initDenseElement(uint32_t(i), StringValue(str));
  }
  rval.setObject(*array);
  return true;
}

// Whether `SpeciesConstructor(regexp, RegExp)` is `RegExp`, for a regexp with
// the default prototype.
static bool HasDefaultRegExpSpecies(JSContext* cx) {
  GlobalObject* global = cx->global();
  auto* proto = global->maybeGetPrototype<NativeObject>(JSProto_RegExp);
  JSObject* ctor = global->maybeGetConstructor(JSProto_RegExp);
  if (!proto || !ctor) {
    return false;
  }
  mozilla::Maybe<PropertyInfo> prop =
      proto->lookupPure(cx->names().constructor);
  if (prop.isNothing() || !prop->isDataProperty() ||
      proto->getSlot(prop->slot()) != ObjectValue(*ctor)) {
    return false;
  }
  auto* nctor = &ctor->as<NativeObject>();
  prop = nctor->lookupPure(
      PropertyKey::Symbol(cx->wellKnownSymbols().species));
  if (prop.isNothing() || !prop->isAccessorProperty()) {
    return false;
  }
  JSObject* getter = nctor->getGetter(*prop);
  if (!getter || !getter->is<JSFunction>() ||
      !getter->as<JSFunction>().isSelfHostedBuiltin()) {
    return false;
  }
  PropertyName* name =
      GetClonedSelfHostedFunctionName(&getter->as<JSFunction>());
  return name && StringEqualsLiteral(name, "$RegExpSpecies");
}

// string.split(regexp). As `RegExpSplit`'s optimized path without a limit.
static bool RegExpSplitString(JSContext* cx, RegExpRunner& runner,
                              Handle<JSString*> string,
                              MutableHandle<Value> rval) {
  size_t size = runner.input()->length();
  Rooted<GCVector<Value, 32>> parts(cx, GCVector<Value, 32>(cx));
  if (size == 0) {
    RegExpRunStatus status = runner.match(0);
    if (status == RegExpRunStatus::Error ||
        (status == RegExpRunStatus::Success_NotFound &&
         !parts.append(StringValue(string)))) {
      return false;
    }
  } else {
    size_t last = 0;
    size_t index = 0;
    auto appendPart = [&](size_t start, size_t limit) {
      JSLinearString* str =
          NewMatchString(cx, runner.input(), start, limit - start);
      return str && parts.append(StringValue(str));
    };
    while (index < size) {
      RegExpRunStatus status = runner.match(index);
      if (status == RegExpRunStatus::Error) {
        return false;
      }
      if (status == RegExpRunStatus::Success_NotFound) {
        break;
      }
      size_t start = size_t(runner.pair().start);
      size_t limit = size_t(runner.pair().limit);
      if (start >= size) {
        break;
      }
      if (limit == last) {
        index = runner.advance(start);
        continue;
      }
      if (!appendPart(last, start)) {
        return false;
      }
      last = limit;
      for (size_t i = 1; i < runner.matches().length(); i++) {
        const MatchPair& capture = runner.matches()[i];
        if (capture.isUndefined() ? !parts.append(UndefinedValue())
                                  : !appendPart(size_t(capture.start),
                                                size_t(capture.limit))) {
          return false;
        }
      }
      index = last;
    }
    if (!appendPart(last, size)) {
      return false;
    }
  }
  ArrayObject* array =
      NewDenseCopiedArray(cx, uint32_t(parts.length()), parts.begin());
  if (!array) {
    return false;
  }
  rval.setObject(*array);
  return true;
}

/*
 * The String.prototype methods that take a regexp, run without the self-hosted
 * code: `frame` is a call's rooted frame `[callee, this, args...]`. Handles the
 * ordinary cases: a primitive string, an optimizable regexp that isn't sticky
 * and, for `replace`, a string or a function to replace with. A regexp with
 * named groups can only have a replacement without substitutions. In other
 * cases, *handled is false and nothing happened.
 */
bool js::NightRegExpBuiltin(JSContext* cx, uint32_t kind, const Value* frame,
                            MutableHandle<Value> rval, bool* handled) {
  *handled = false;
  if (!frame[1].isString() || !frame[2].isObject() ||
      !IsOptimizableRegExpObject(&frame[2].toObject(), cx)) {
    return true;
  }
  RegExpObject* regexp = &frame[2].toObject().as<RegExpObject>();
  if (regexp->getFlags().sticky() ||
      (!regexp->getFlags().global() && !regexp->getLastIndex().isNumber())) {
    return true;
  }
  Rooted<JSLinearString*> replacement(cx);
  Rooted<Value> replacer(cx);
  bool substitutes = false;
  switch (kind) {
    case night::Night_regexpBuiltinReplace:
      if (IsCallable(frame[3])) {
        replacer = frame[3];
        break;
      }
      if (!frame[3].isString()) {
        return true;
      }
      replacement = frame[3].toString()->ensureLinear(cx);
      if (!replacement) {
        return false;
      }
      substitutes = replacement->length() > 1 && StringHasDollar(replacement);
      break;
    case night::Night_regexpBuiltinMatch:
      break;
    case night::Night_regexpBuiltinSplit:
      if (!frame[3].isUndefined() || !HasDefaultRegExpSpecies(cx)) {
        return true;
      }
      break;
    default:
      MOZ_CRASH("unknown regexp builtin");
  }

  Rooted<JSString*> string(cx, frame[1].toString());
  RegExpRunner runner(cx);
  if (!runner.init(&frame[2].toObject().as<RegExpObject>(), string)) {
    return false;
  }
  bool simple = !replacer.isObject() && !substitutes;
  if (!simple && runner.shared()->numNamedCaptures() > 0) {
    return true;
  }
  *handled = true;
  bool ok;
  switch (kind) {
    case night::Night_regexpBuiltinReplace:
      if (simple) {
        ok = RegExpReplaceString(cx, runner, string, replacement, rval);
      } else if (replacer.isObject()) {
        auto append = [&](StringBuilder& sb) {
          return AppendReplacerResult(cx, runner, string, replacer, sb);
        };
        ok = ReplaceMatches(cx, runner, string, append, rval);
      } else {
        Substitution substitution(replacement);
        auto append = [&](StringBuilder& sb) {
          return substitution.append(runner, sb);
        };
        ok = substitution.init(cx, uint32_t(runner.matches().length() - 1)) &&
             ReplaceMatches(cx, runner, string, append, rval);
      }
      break;
    case night::Night_regexpBuiltinMatch:
      ok = RegExpMatchString(cx, runner, string, rval);
      break;
    default:
      ok = RegExpSplitString(cx, runner, string, rval);
      break;
  }
  runner.publishStatics();
  return ok;
}

bool js::NightRegExpLeafRow(JSContext* cx, RegExpObject* reobj,
                            uint32_t* shared, uint32_t* latin1Idx,
                            uint32_t* twobyteIdx) {
  JS::AutoCheckCannotGC nogc;
  if (!reobj->hasShared()) {
    return false;
  }
  RegExpShared* re = reobj->getShared();
  if (re->kind() == RegExpShared::Kind::Unparsed) {
    return false;
  }
  const js::night::NightRegexEntry* e = irregexp::NightRegexEntryFor(cx, re);
  if (!e || e->pairCount > js::night::Night_regexLeafMaxPairs ||
      (e->latin1Idx == 0 && e->twobyteIdx == 0)) {
    return false;
  }
  *shared = uint32_t(reinterpret_cast<uintptr_t>(re));
  *latin1Idx = e->latin1Idx;
  *twobyteIdx = e->twobyteIdx;
  return true;
}

namespace js {
namespace irregexp {

// Try the AOT-compiled Wasm matcher for this RegExpShared. Returns true and
// sets *out when the matcher decided the match (found / not found); returns
// false to fall back to the ordinary irregexp path (no matcher for this
// pattern/encoding, or the matcher gave up: backtrack budget or stack limit).
// Called from RegExpShared::execute -- the funnel every regexp-builtin path
// goes through -- so a hit skips the jit-choice + interpreter layering
// entirely. The resolved matcher is cached on the shared: after the first
// call, dispatch is one load + call_indirect.
static_assert(js::night::kRegexMatcherSuccess == kExternalMatcherSuccess);
static_assert(js::night::kRegexMatcherFailure == kExternalMatcherFailure);

// The AOT matcher entry for `re`, resolving the shared's external word on
// first use; null where there is none.
const js::night::NightRegexEntry* NightRegexEntryFor(JSContext* cx,
                                                     RegExpShared* re) {
  js::night::NightRuntimeData& aot = js::night::NightData(cx);
  if (aot.regexTableCount == 0) {
    return nullptr;
  }
  // The shared's external word caches the lookup: 0 unresolved, 1 no
  // matcher, else table index + 2.
  uint32_t word = re->externalWord();
  if (word == 0) {
    // Resolve once per shared: match (pattern chars, flags) against the
    // published table.
    word = 1;
    JSAtom* src = re->getSource();
    uint32_t flags = re->getFlags().value();
    JS::AutoCheckCannotGC nogc;
    for (uint32_t i = 0; i < aot.regexTableCount; i++) {
      const js::night::NightRegexEntry& e = aot.regexTable[i];
      if (e.flags != flags || e.patternLen != src->length()) {
        continue;
      }
      bool equal = true;
      if (src->hasLatin1Chars()) {
        const JS::Latin1Char* c = src->latin1Chars(nogc);
        for (uint32_t j = 0; j < e.patternLen; j++) {
          if (char16_t(c[j]) != e.pattern[j]) {
            equal = false;
            break;
          }
        }
      } else {
        equal = mozilla::ArrayEqual(src->twoByteChars(nogc), e.pattern,
                                    size_t(e.patternLen));
      }
      if (equal) {
        word = i + 2;
        break;
      }
    }
    re->setExternalWord(word);
  }
  if (word == 1) {
    return nullptr;
  }
  return &aot.regexTable[word - 2];
}

bool TryNightRegexMatch(JSContext* cx, MutableHandleRegExpShared re,
                        Handle<JSLinearString*> input, size_t startIndex,
                        VectorMatchPairs* matches, bool latin1,
                        RegExpRunStatus* out) {
  js::night::NightRuntimeData& aot = js::night::NightData(cx);
  const js::night::NightRegexEntry* ep = NightRegexEntryFor(cx, re);
  if (!ep) {
    return false;
  }
  const js::night::NightRegexEntry& e = *ep;
  uint32_t funcIdx = latin1 ? e.latin1Idx : e.twobyteIdx;
  if (funcIdx == 0 || matches->pairCount() != e.pairCount) {
    return false;
  }
  int32_t status =
      RunMatcher(aot, funcIdx, input, startIndex, matches->pairsRaw());
  if (status == js::night::kRegexMatcherSuccess) {
    aot.regexNightMatches++;
    *out = RegExpRunStatus::Success;
    return true;
  }
  if (status == js::night::kRegexMatcherFailure) {
    aot.regexNightMatches++;
    *out = RegExpRunStatus::Success_NotFound;
    return true;
  }
  // RETRY (budget/stack): rerun this match in the interpreter.
  aot.regexNightFallbacks++;
  return false;
}

}  // namespace irregexp
}  // namespace js
#endif  // ENABLE_JS_NIGHTMONKEY
