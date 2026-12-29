/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

// Snapshot-registration extras, shared with the in-process batch: the
// self-hosted functions to compile and the regexp program capture (forced
// irregexp bytecode compilation), plus their serialization into the
// registration block for the external `nightmonkey` transform.

#include "runtime/NightHooks.h"

#include "mozilla/Assertions.h"

#include <algorithm>
#include <array>
#include <functional>
#include <malloc.h>
#include <set>
#include <stdio.h>
#include <stdlib.h>
#include <string>
#include <string_view>
#include <string.h>
#include <unordered_map>
#include <utility>
#include <vector>

#include "irregexp/RegExpShim.h"  // ByteArrayData::data (inline)
#include "gc/AllocKind.h"
#include "js/GCVector.h"
#include "js/RealmOptions.h"
#include "runtime/Night.h"
#include "runtime/NightEnv.h"
#include "runtime/NightInlineHeap.h"
#include "runtime/NightRegistration.h"
#include "vm/ArrayObject.h"
#include "vm/EnvironmentObject.h"
#include "vm/GlobalObject.h"
#include "vm/BytecodeUtil.h"
#include "vm/JSAtomUtils.h"
#include "vm/JSContext.h"
#include "vm/JSFunction.h"
#include "vm/JSScript.h"
#include "vm/NativeObject.h"
#include "vm/PlainObject.h"
#include "vm/RegExpObject.h"
#include "vm/Shape.h"
#include "vm/StringType.h"
#include "vm/TypedArrayObject.h"

#include "gc/GC-inl.h"
#include "vm/JSObject-inl.h"
#include "vm/BytecodeIterator-inl.h"
#include "vm/BytecodeLocation-inl.h"
#include "vm/JSScript-inl.h"
#include "vm/NativeObject-inl.h"

using namespace js;

// Self-hosted builtins that are compiled, with the self-hosted functions that
// they use, if the program contains all of `names`. A builtin that the program
// reaches without its name is interpreted. Besides property and variable names,
// a program can contain these:
//   <regexp>      a regexp literal, or the name `RegExp`
//   <generator>   a generator
//   <async>       an async function or generator
//   <iterator>    something that makes an iterator, or the name `Iterator`
//   <typed array> the name of a typed array constructor
// All property and variable names count as present if the program may evaluate
// source at run time: that code is interpreted, but the builtins it calls need
// not be.
// The `next` methods of the engine's Array, Map, Set and String iterators must
// stay out: their calls handle interrupts (`CallIteratorBuiltin`), which compiled
// code doesn't. The runtime calls the matchers of regexps for `exec` and `test`
// itself.
struct SelfHostedBuiltin {
  const char* path;
  std::array<const char*, 2> names;
};
static constexpr SelfHostedBuiltin kSelfHosted[] = {
    {"%IteratorIdentity%", {}},
    {"Object.prototype.valueOf", {}},
    {"String.prototype.@@iterator", {}},
    {"Array.from", {"from", "Array"}},
    {"Array.prototype.at", {"at"}},
    {"Array.prototype.copyWithin", {"copyWithin"}},
    {"Array.prototype.entries", {"entries"}},
    {"Array.prototype.every", {"every"}},
    {"Array.prototype.fill", {"fill"}},
    {"Array.prototype.filter", {"filter"}},
    {"Array.prototype.find", {"find"}},
    {"Array.prototype.findIndex", {"findIndex"}},
    {"Array.prototype.findLast", {"findLast"}},
    {"Array.prototype.findLastIndex", {"findLastIndex"}},
    {"Array.prototype.flat", {"flat"}},
    {"Array.prototype.flatMap", {"flatMap"}},
    {"Array.prototype.forEach", {"forEach"}},
    {"Array.prototype.keys", {"keys"}},
    {"Array.prototype.map", {"map"}},
    {"Array.prototype.reduce", {"reduce"}},
    {"Array.prototype.reduceRight", {"reduceRight"}},
    {"Array.prototype.some", {"some"}},
    {"Array.prototype.toReversed", {"toReversed"}},
    {"Array.prototype.toSorted", {"toSorted"}},
    {"Array.prototype.toString", {"toString"}},
    {"Error.prototype.toString", {"toString"}},
    {"Map.groupBy", {"groupBy", "Map"}},
    {"Map.prototype.forEach", {"forEach", "Map"}},
    {"Map.prototype.getOrInsertComputed", {"getOrInsertComputed"}},
    {"Number.isFinite", {"isFinite", "Number"}},
    {"Number.isInteger", {"isInteger"}},
    {"Number.isNaN", {"isNaN", "Number"}},
    {"Number.isSafeInteger", {"isSafeInteger"}},
    {"Object.defineProperty", {"defineProperty"}},
    {"Object.fromEntries", {"fromEntries"}},
    {"Object.getOwnPropertyDescriptor", {"getOwnPropertyDescriptor"}},
    {"Object.getOwnPropertyDescriptors", {"getOwnPropertyDescriptors"}},
    {"Object.getPrototypeOf", {"getPrototypeOf"}},
    {"Object.groupBy", {"groupBy"}},
    {"Object.hasOwn", {"hasOwn"}},
    {"Object.isExtensible", {"isExtensible"}},
    {"Object.prototype.hasOwnProperty", {"hasOwnProperty"}},
    {"Promise.prototype.finally", {"finally"}},
    {"Reflect.apply", {"apply", "Reflect"}},
    {"Reflect.construct", {"construct", "Reflect"}},
    {"Reflect.defineProperty", {"defineProperty", "Reflect"}},
    {"Reflect.get", {"get", "Reflect"}},
    {"Reflect.getOwnPropertyDescriptor",
     {"getOwnPropertyDescriptor", "Reflect"}},
    {"Reflect.has", {"has", "Reflect"}},
    {"RegExp.prototype.@@match", {"match", "<regexp>"}},
    {"RegExp.prototype.@@matchAll", {"matchAll", "<regexp>"}},
    {"RegExp.prototype.@@replace", {"replace", "<regexp>"}},
    {"RegExp.prototype.@@replace", {"replaceAll", "<regexp>"}},
    {"RegExp.prototype.@@search", {"search", "<regexp>"}},
    {"RegExp.prototype.@@split", {"split", "<regexp>"}},
    {"RegExp.prototype.toString", {"toString", "<regexp>"}},
    {"Set.prototype.difference", {"difference", "Set"}},
    {"Set.prototype.forEach", {"forEach", "Set"}},
    {"Set.prototype.intersection", {"intersection", "Set"}},
    {"Set.prototype.isDisjointFrom", {"isDisjointFrom"}},
    {"Set.prototype.isSubsetOf", {"isSubsetOf"}},
    {"Set.prototype.isSupersetOf", {"isSupersetOf"}},
    {"Set.prototype.symmetricDifference", {"symmetricDifference"}},
    {"Set.prototype.union", {"union", "Set"}},
    {"String.prototype.concat", {"concat"}},
    {"String.prototype.match", {"match"}},
    {"String.prototype.matchAll", {"matchAll"}},
    {"String.prototype.padEnd", {"padEnd"}},
    {"String.prototype.padStart", {"padStart"}},
    {"String.prototype.repeat", {"repeat"}},
    {"String.prototype.replace", {"replace"}},
    {"String.prototype.replaceAll", {"replaceAll"}},
    {"String.prototype.search", {"search"}},
    {"String.prototype.slice", {"slice"}},
    {"String.prototype.split", {"split"}},
    {"String.prototype.substr", {"substr"}},
    {"String.prototype.substring", {"substring"}},
    {"String.raw", {"raw"}},
    {"WeakMap.prototype.getOrInsertComputed",
     {"getOrInsertComputed", "WeakMap"}},
    {"isFinite", {"isFinite"}},
    {"isNaN", {"isNaN"}},
    {"%MapConstructorInit%", {"Map"}},
    {"%SetConstructorInit%", {"Set"}},
    {"%WeakMapConstructorInit%", {"WeakMap"}},
    {"%RegExpStringIteratorNext%", {"matchAll"}},
    {"%GeneratorNext%", {"<generator>"}},
    {"%GeneratorReturn%", {"<generator>"}},
    {"%GeneratorThrow%", {"<generator>"}},
    {"%AsyncFunctionNext%", {"<async>"}},
    {"%AsyncFunctionThrow%", {"<async>"}},
    {"%AsyncGeneratorNext%", {"<async>", "<generator>"}},
    {"%AsyncGeneratorReturn%", {"<async>", "<generator>"}},
    {"%AsyncGeneratorThrow%", {"<async>", "<generator>"}},
    {"%AsyncIteratorIdentity%", {"<async>", "<generator>"}},
    {"Iterator.concat", {"concat", "Iterator"}},
    {"Iterator.from", {"from", "Iterator"}},
    {"Iterator.prototype.drop", {"drop", "<iterator>"}},
    {"Iterator.prototype.every", {"every", "<iterator>"}},
    {"Iterator.prototype.filter", {"filter", "<iterator>"}},
    {"Iterator.prototype.find", {"find", "<iterator>"}},
    {"Iterator.prototype.flatMap", {"flatMap", "<iterator>"}},
    {"Iterator.prototype.forEach", {"forEach", "<iterator>"}},
    {"Iterator.prototype.map", {"map", "<iterator>"}},
    {"Iterator.prototype.reduce", {"reduce", "<iterator>"}},
    {"Iterator.prototype.some", {"some", "<iterator>"}},
    {"Iterator.prototype.take", {"take", "<iterator>"}},
    {"Iterator.prototype.toArray", {"toArray", "<iterator>"}},
    {"Int8Array.from", {"from", "<typed array>"}},
    {"Int8Array.of", {"of", "<typed array>"}},
    {"Int8Array.prototype.at", {"at", "<typed array>"}},
    {"Int8Array.prototype.entries", {"entries", "<typed array>"}},
    {"Int8Array.prototype.every", {"every", "<typed array>"}},
    {"Int8Array.prototype.filter", {"filter", "<typed array>"}},
    {"Int8Array.prototype.find", {"find", "<typed array>"}},
    {"Int8Array.prototype.findIndex", {"findIndex", "<typed array>"}},
    {"Int8Array.prototype.findLast", {"findLast", "<typed array>"}},
    {"Int8Array.prototype.findLastIndex", {"findLastIndex", "<typed array>"}},
    {"Int8Array.prototype.forEach", {"forEach", "<typed array>"}},
    {"Int8Array.prototype.keys", {"keys", "<typed array>"}},
    {"Int8Array.prototype.map", {"map", "<typed array>"}},
    {"Int8Array.prototype.reduce", {"reduce", "<typed array>"}},
    {"Int8Array.prototype.reduceRight", {"reduceRight", "<typed array>"}},
    {"Int8Array.prototype.some", {"some", "<typed array>"}},
    {"Int8Array.prototype.toSorted", {"toSorted", "<typed array>"}},
    {"Int8Array.prototype.values", {"values", "<typed array>"}},
};

// One collected regexp program (both subject encodings).
struct NightRegexProgram {
  std::u16string pattern;
  uint32_t flags = 0;
  // The string that the regexp matches, if it only matches that string. It
  // then has no bytecode.
  std::u16string atom;
  std::vector<uint8_t> latin1;
  std::vector<uint8_t> twobyte;
  uint32_t numRegisters = 0;
  uint32_t pairCount = 0;
};

static std::u16string AtomChars(JSAtom* atom) {
  JS::AutoCheckCannotGC nogc;
  if (atom->hasLatin1Chars()) {
    const JS::Latin1Char* c = atom->latin1Chars(nogc);
    return std::u16string(c, c + atom->length());
  }
  return std::u16string(atom->twoByteChars(nogc), atom->length());
}

// Force irregexp BYTECODE compilation of a regexp for both subject
// encodings. Any failure just skips the regex (it stays on the interpreter
// at runtime). May GC.
static void CollectOneRegex(JSContext* cx, JS::Handle<RegExpObject*> reobj,
                            std::set<std::pair<std::u16string, uint32_t>>& seen,
                            std::vector<NightRegexProgram>& out) {
  JS::Rooted<JSAtom*> pattern(cx, reobj->getSource());
  uint32_t flagsVal = reobj->getFlags().value();

  std::u16string pat = AtomChars(pattern);
  if (!seen.insert({pat, flagsVal}).second) {
    return;
  }

  RegExpShared* sharedRaw = RegExpObject::getShared(cx, reobj);
  if (!sharedRaw) {
    if (cx->isExceptionPending()) {
      cx->clearPendingException();
    }
    return;
  }
  JS::Rooted<RegExpShared*> shared(cx, sharedRaw);

  // The sample input only selects the compilation slot (and feeds the
  // Boyer-Moore frequency sampling); compile once per encoding.
  JS::Rooted<JSLinearString*> l1sample(cx, cx->names().length);
  static const char16_t kWide[] = {0x1234};
  JS::Rooted<JSLinearString*> tbsample(cx, NewStringCopyN<CanGC>(cx, kWide, 1));
  if (!tbsample) {
    if (cx->isExceptionPending()) {
      cx->clearPendingException();
    }
    return;
  }
  MOZ_ASSERT(l1sample->hasLatin1Chars() && !tbsample->hasLatin1Chars());
  if (!RegExpShared::compileIfNecessary(cx, &shared, l1sample,
                                        RegExpShared::CodeKind::Bytecode) ||
      !RegExpShared::compileIfNecessary(cx, &shared, tbsample,
                                        RegExpShared::CodeKind::Bytecode)) {
    if (cx->isExceptionPending()) {
      cx->clearPendingException();
    }
    return;
  }
  if (shared->kind() == RegExpShared::Kind::Atom) {
    // The matchers for plain strings don't implement these flags.
    JS::RegExpFlags flags = shared->getFlags();
    if (!flags.sticky() && !flags.unicode() && !flags.unicodeSets()) {
      NightRegexProgram prog;
      prog.pattern = std::move(pat);
      prog.flags = flagsVal;
      prog.atom = AtomChars(shared->patternAtom());
      prog.pairCount = uint32_t(shared->pairCount());
      out.push_back(std::move(prog));
    }
    return;
  }
  RegExpShared::ByteCode* bcL1 = shared->getByteCode(/*latin1=*/true);
  RegExpShared::ByteCode* bcTB = shared->getByteCode(/*latin1=*/false);
  if (!bcL1 && !bcTB) {
    return;
  }
  NightRegexProgram prog;
  prog.pattern = std::move(pat);
  prog.flags = flagsVal;
  if (bcL1) {
    prog.latin1.assign(bcL1->data(), bcL1->data() + bcL1->length());
  }
  if (bcTB) {
    prog.twobyte.assign(bcTB->data(), bcTB->data() + bcTB->length());
  }
  prog.numRegisters = shared->getMaxRegisters();
  prog.pairCount = uint32_t(shared->pairCount());
  out.push_back(std::move(prog));
}

// How much irregexp bytecode to collect for regexps that the registered scripts
// don't spell out. A program can cache arbitrarily many regexps, and their
// matchers are about 13 times as large as the bytecode.
static constexpr size_t kMaxHeapRegexBytecode = 512 * 1024;
// How much of it to choose from. The bytecode of live regexps stays in the
// snapshot, whether they are chosen or not.
static constexpr size_t kMaxHeapRegexCandidates = 8 * kMaxHeapRegexBytecode;

// Whether `obj` is a regexp with a pattern. A regexp whose constructor threw a
// SyntaxError has none.
static bool IsInitializedRegExp(JSObject* obj) {
  constexpr size_t kSourceSlot = RegExpObject::flagsSlot() - 1;
  return obj->is<RegExpObject>() &&
         obj->as<RegExpObject>().getReservedSlot(kSourceSlot).isString();
}

// Create the regexps of the calls `new RegExp("...")`, `RegExp("...")` and the
// same with a flags string in `script`, and append them. May GC.
static bool AppendConstantRegExps(JSContext* cx, JS::Handle<JSScript*> script,
                                  JS::MutableHandleVector<JSObject*> regexps) {
  JS::Rooted<JSAtom*> pattern(cx);
  for (jsbytecode* pc = script->code(); pc < script->codeEnd();
       pc = GetNextPc(pc)) {
    if (JSOp(*pc) != JSOp::GetGName ||
        script->getName(pc) != cx->names().RegExp) {
      continue;
    }
    jsbytecode* thisPc = GetNextPc(pc);
    if (JSOp(*thisPc) != JSOp::IsConstructing &&
        JSOp(*thisPc) != JSOp::Undefined) {
      continue;
    }
    jsbytecode* patternPc = GetNextPc(thisPc);
    if (JSOp(*patternPc) != JSOp::String) {
      continue;
    }
    jsbytecode* flagsPc = GetNextPc(patternPc);
    bool hasFlags = JSOp(*flagsPc) == JSOp::String;
    // The call, or the copy of the callee that is `new.target`.
    JSOp end = JSOp(*(hasFlags ? GetNextPc(flagsPc) : flagsPc));
    if (end != JSOp::DupAt && end != JSOp::Call) {
      continue;
    }
    JS::RegExpFlags flags = JS::RegExpFlag::NoFlags;
    RegExpObject* regexp = nullptr;
    pattern = AtomizeString(cx, script->getString(patternPc));
    if (pattern && (!hasFlags || ParseRegExpFlags(
                                     cx, script->getString(flagsPc), &flags))) {
      regexp = RegExpObject::create(cx, pattern, flags, TenuredObject);
    }
    if (!regexp) {
      // The call will throw.
      cx->clearPendingException();
      continue;
    }
    if (!regexps.append(regexp)) {
      return false;
    }
  }
  return true;
}

// Collect the programs of all regexps that exist now: first the literals of
// the registered scripts and the results of their constructor calls with
// constant arguments, then the other RegExpObjects in the zone (created by the
// constructor, or literals in other scripts). May GC.
static bool CollectRegexPrograms(JSContext* cx,
                                 std::vector<NightRegexProgram>& out) {
  JS::RootedVector<JSObject*> regexps(cx);
  JS::Rooted<JSScript*> script(cx);
  for (size_t i = 0; i < night::NightAllScriptsLength(); i++) {
    script = night::NightAllScriptAt(i);
    for (JS::GCCellPtr thing : script->gcthings()) {
      if (thing && thing.is<JSObject>() &&
          IsInitializedRegExp(&thing.as<JSObject>()) &&
          !regexps.append(&thing.as<JSObject>())) {
        return false;
      }
    }
    if (!AppendConstantRegExps(cx, script, &regexps)) {
      return false;
    }
  }
  size_t numConstant = regexps.length();
  for (gc::AllocKind kind : gc::ObjectAllocKinds()) {
    for (auto obj = cx->zone()->cellIter<JSObject>(kind); !obj.done();
         obj.next()) {
      if (IsInitializedRegExp(obj) && !regexps.append(obj)) {
        return false;
      }
    }
  }
  std::set<std::pair<std::u16string, uint32_t>> seen;
  JS::Rooted<RegExpObject*> reobj(cx);
  // Prefer small regexps, so that a few large ones don't use up the limits. How
  // large the bytecode is only shows after compiling, so the first order is by the
  // length of the pattern.
  std::vector<std::pair<size_t, size_t>> order;
  for (size_t i = 0; i < regexps.length(); i++) {
    size_t length = regexps[i]->as<RegExpObject>().getSource()->length();
    order.emplace_back(i < numConstant ? 0 : length, i);
  }
  std::sort(order.begin() + numConstant, order.end());
  auto size = [](const NightRegexProgram& prog) {
    return prog.latin1.size() + prog.twobyte.size();
  };
  std::vector<NightRegexProgram> heap;
  size_t candidateBytes = 0;
  for (size_t i = 0;
       i < order.size() && candidateBytes < kMaxHeapRegexCandidates; i++) {
    reobj = &regexps[order[i].second]->as<RegExpObject>();
    if (i < numConstant) {
      CollectOneRegex(cx, reobj, seen, out);
      continue;
    }
    size_t before = heap.size();
    CollectOneRegex(cx, reobj, seen, heap);
    if (heap.size() != before) {
      candidateBytes += size(heap.back());
    }
  }
  std::stable_sort(heap.begin(), heap.end(), [&](const auto& a, const auto& b) {
    return size(a) < size(b);
  });
  size_t heapBytes = 0;
  for (NightRegexProgram& prog : heap) {
    heapBytes += size(prog);
    if (heapBytes > kMaxHeapRegexBytecode) {
      break;
    }
    out.push_back(std::move(prog));
  }
  return true;
}

static void AppendU32(std::vector<uint8_t>& out, uint32_t v) {
  out.push_back(uint8_t(v));
  out.push_back(uint8_t(v >> 8));
  out.push_back(uint8_t(v >> 16));
  out.push_back(uint8_t(v >> 24));
}

// The self-hosted compilation roots with their names (a path from the global, or
// "%Name%"), and the registration block's table of them. The table has the
// scripts as bare addresses, which nothing traces, so this keeps the scripts
// rooted and the offset at which each address was written, for
// `NightSealSelfHostedAddresses`.
struct SelfHostedRoots {
  explicit SelfHostedRoots(JSContext* cx) : scripts(cx), builtins(cx) {}
  PersistentRooted<GCVector<JSScript*, 0, SystemAllocPolicy>> scripts;
  std::vector<std::string> names;
  std::vector<uint8_t> bytes;
  std::vector<uint32_t> offsets;
  // The functions of `kSelfHosted`, or null. They are looked up before the
  // program can replace them.
  PersistentRooted<GCVector<JSFunction*, 0, SystemAllocPolicy>> builtins;
  // How many of the registered scripts have been searched, and what they
  // contain: names in `kSelfHosted` and intrinsics.
  size_t searched = 0;
  std::set<std::string, std::less<>> found;
  std::set<std::string, std::less<>> intrinsics;
};
static SelfHostedRoots* gSelfHosted = nullptr;

// Delazify `function`'s tree and add it to the digest and the self-hosted
// roots, unless it is there already or `function` is not self-hosted.
static bool AddSelfHosted(JSContext* cx, JSFunction* function,
                          std::string name) {
  JS::Rooted<JSFunction*> fun(cx, function);
  if (!fun || !fun->isSelfHostedBuiltin()) {
    return true;
  }
  JS::Rooted<JSScript*> script(cx, JSFunction::getOrCreateScript(cx, fun));
  if (!script) {
    cx->clearPendingException();
    return true;
  }
  auto& scripts = gSelfHosted->scripts.get();
  if (std::find(scripts.begin(), scripts.end(), script) != scripts.end()) {
    return true;
  }
  if (!night::NightAppendDigestTree(cx, script) || !scripts.append(script)) {
    return false;
  }
  gSelfHosted->names.push_back(std::move(name));
  return true;
}

// Add to `found` what `script` contains of the names in `kSelfHosted`, and to
// `intrinsics` the names of those that it uses.
static void SearchScript(JSScript* script,
                         std::set<std::string, std::less<>>* found,
                         std::set<std::string, std::less<>>* intrinsics) {
  static const std::set<std::string_view> names = [] {
    std::set<std::string_view> names;
    for (const SelfHostedBuiltin& f : kSelfHosted) {
      for (const char* name : f.names) {
        if (name) {
          names.insert(name);
        }
      }
    }
    return names;
  }();
  JS::AutoCheckCannotGC nogc;
  auto chars = [&](JSAtom* atom) {
    return atom->hasLatin1Chars()
               ? std::string_view(reinterpret_cast<const char*>(
                                      atom->latin1Chars(nogc)),
                                  atom->length())
               : std::string_view();
  };
  bool selfHosted = script->selfHosted();
  // The name of the global variable whose property is read, as in
  // `Object.keys`. The functions of `Object` don't make iterators.
  std::string_view global;
  for (const BytecodeLocation& loc : AllBytecodesIterable(script)) {
    if (loc.is(JSOp::GetIntrinsic)) {
      intrinsics->emplace(chars(loc.getPropertyName(script)));
    }
    if (selfHosted || loc.is(JSOp::Dup)) {
      continue;
    }
    if (loc.is(JSOp::Eval) || loc.is(JSOp::StrictEval) ||
        loc.is(JSOp::SpreadEval) || loc.is(JSOp::StrictSpreadEval)) {
      found->emplace("<eval>");
    } else if (global == "Function" && !loc.is(JSOp::GetProp) &&
               !loc.is(JSOp::Instanceof)) {
      found->emplace("<eval>");
    }
    if (loc.is(JSOp::GetProp)) {
      std::string_view name = chars(loc.getPropertyName(script));
      if (name == "iterator" || name == "matchAll" ||
          (global != "Object" &&
           (name == "entries" || name == "keys" || name == "values"))) {
        found->emplace("<iterator>");
      }
    }
    global = loc.is(JSOp::GetGName) ? chars(loc.getPropertyName(script))
                                    : std::string_view();
    if (loc.is(JSOp::RegExp)) {
      found->emplace("<regexp>");
    }
  }
  if (selfHosted) {
    return;
  }
  if (script->isGenerator()) {
    found->emplace("<generator>");
    found->emplace("<iterator>");
  }
  if (script->isAsync()) {
    found->emplace("<async>");
  }
  for (JS::GCCellPtr thing : script->gcthings()) {
    if (!thing || !thing.is<JSString>() || !thing.as<JSString>().isAtom()) {
      continue;
    }
    std::string_view name = chars(&thing.as<JSString>().asAtom());
    if (names.count(name)) {
      found->emplace(name);
    }
    if (name == "eval" || name == "evaluate") {
      found->emplace("<eval>");
    } else if (name == "RegExp") {
      found->emplace("<regexp>");
    } else if (name == "Iterator") {
      found->emplace("<iterator>");
    } else if (name.size() > 5 && name.substr(name.size() - 5) == "Array") {
      found->emplace("<typed array>");
    }
  }
}

// Find the self-hosted functions to compile, which are those of `kSelfHosted`
// that the registered scripts need, and all self-hosted functions that these
// and the registered scripts use. A later call adds what scripts need that were
// registered since.
static bool ResolveSelfHostedRoots(JSContext* cx) {
  if (!gSelfHosted) {
    gSelfHosted = js_new<SelfHostedRoots>(cx);
    if (!gSelfHosted) {
      return false;
    }
    for (const SelfHostedBuiltin& f : kSelfHosted) {
      JSFunction* fun = night::ResolveGlobalPath(cx, f.path, strlen(f.path));
      // A builtin that isn't self-hosted anymore drops out of the batch.
      if (!fun || !fun->isSelfHostedBuiltin()) {
        fprintf(stderr, "night: WARNING: no self-hosted %s\n", f.path);
      }
      if (!gSelfHosted->builtins.get().append(fun)) {
        return false;
      }
    }
  }
  SelfHostedRoots& roots = *gSelfHosted;
  while (roots.searched < night::NightAllScriptsLength()) {
    std::set<std::string, std::less<>> intrinsics;
    for (; roots.searched < night::NightAllScriptsLength(); roots.searched++) {
      SearchScript(night::NightAllScriptAt(roots.searched), &roots.found,
                   &intrinsics);
    }
    auto found = [&](const char* name) {
      return !name || roots.found.count(name) ||
             (name[0] != '<' && roots.found.count("<eval>"));
    };
    for (size_t i = 0; i < std::size(kSelfHosted); i++) {
      const SelfHostedBuiltin& f = kSelfHosted[i];
      bool needed = std::all_of(f.names.begin(), f.names.end(), found);
      if (needed && !AddSelfHosted(cx, roots.builtins.get()[i], f.path)) {
        return false;
      }
    }
    for (const std::string& name : intrinsics) {
      if (!roots.intrinsics.insert(name).second) {
        continue;
      }
      std::string path = "%" + name + "%";
      JSFunction* fun = night::ResolveGlobalPath(cx, path.c_str(), path.size());
      if (!AddSelfHosted(cx, fun, std::move(path))) {
        return false;
      }
    }
  }
  return true;
}

static void PadTo4(std::vector<uint8_t>& out) {
  while (out.size() % 4 != 0) {
    out.push_back(0);
  }
}

// Record the programs of all regexps that exist now in the registration block,
// replacing those of an earlier call. May GC. Format (read by the external
// tool):
//   u32 count, per entry: u32 flags, u32 numRegisters, u32 pairCount,
//   u32 patternLen, patternLen x u16 (padded to 4), u32 atomLen, atomLen x u16
//   (padded to 4), u32 latin1Len, bytes (padded to 4), u32 twobyteLen, bytes
//   (padded to 4).
// The buffer lives as long as the registration block that points to it.
static bool CaptureRegexPrograms(JSContext* cx) {
  static std::vector<uint8_t>* reBytes = nullptr;
  if (!reBytes) {
    reBytes = js_new<std::vector<uint8_t>>();
    if (!reBytes) {
      return false;
    }
  }
  std::vector<NightRegexProgram> regexPrograms;
  if (!CollectRegexPrograms(cx, regexPrograms)) {
    return false;
  }
  reBytes->clear();
  AppendU32(*reBytes, uint32_t(regexPrograms.size()));
  for (const NightRegexProgram& rp : regexPrograms) {
    AppendU32(*reBytes, rp.flags);
    AppendU32(*reBytes, rp.numRegisters);
    AppendU32(*reBytes, rp.pairCount);
    for (const std::u16string& str : {rp.pattern, rp.atom}) {
      AppendU32(*reBytes, uint32_t(str.size()));
      for (char16_t c : str) {
        reBytes->push_back(uint8_t(c));
        reBytes->push_back(uint8_t(c >> 8));
      }
      PadTo4(*reBytes);
    }
    AppendU32(*reBytes, uint32_t(rp.latin1.size()));
    reBytes->insert(reBytes->end(), rp.latin1.begin(), rp.latin1.end());
    PadTo4(*reBytes);
    AppendU32(*reBytes, uint32_t(rp.twobyte.size()));
    reBytes->insert(reBytes->end(), rp.twobyte.begin(), rp.twobyte.end());
    PadTo4(*reBytes);
  }
  night::NightRegistration& reg = night::gNightRegistration;
  reg.regexPrograms = uint32_t(reinterpret_cast<uintptr_t>(reBytes->data()));
  reg.regexProgramsLen = uint32_t(reBytes->size());
#ifdef NIGHTMONKEY_DEBUG
  fprintf(stderr, "night: %zu regexp programs\n", regexPrograms.size());
#endif
  return true;
}

// Record the self-hosted roots in the registration block, replacing those of an
// earlier call. May GC. Format (read by the external tool):
//   u32 count, per entry: u32 scriptAddr, u32 nameLen, nameLen UTF-8 bytes
//   (the dotted global path), padded to 4.
static bool CaptureSelfHosted(JSContext* cx) {
  if (!ResolveSelfHostedRoots(cx)) {
    return false;
  }
  std::vector<uint8_t>& bytes = gSelfHosted->bytes;
  bytes.clear();
  gSelfHosted->offsets.clear();
  AppendU32(bytes, uint32_t(gSelfHosted->names.size()));
  for (const std::string& name : gSelfHosted->names) {
    gSelfHosted->offsets.push_back(uint32_t(bytes.size()));
    AppendU32(bytes, 0);
    AppendU32(bytes, uint32_t(name.size()));
    bytes.insert(bytes.end(), name.begin(), name.end());
    PadTo4(bytes);
  }
  night::NightRegistration& reg = night::gNightRegistration;
  reg.selfHosted = uint32_t(reinterpret_cast<uintptr_t>(bytes.data()));
  reg.selfHostedLen = uint32_t(bytes.size());
#ifdef NIGHTMONKEY_DEBUG
  fprintf(stderr, "night: snapshot extras: %zu selfhosted scripts\n",
          gSelfHosted->names.size());
#endif
  return true;
}

bool js::NightSnapshotCaptureExtras(JSContext* cx, JS::Handle<JSScript*> root) {
  night::NightRegistration& reg = night::gNightRegistration;
  if (reg.numRoots == 0) {
    return false;
  }

  // Both may GC. The addresses that are written down are re-derived at seal
  // time (NightSealSelfHostedAddresses).
  return CaptureSelfHosted(cx) && CaptureRegexPrograms(cx);
}

// ---- heap oracle -----------------------------------------------------------

namespace {

// One transcribed object. `kind` mirrors the reader's ObjectKind codes.
struct NightHeapEntry {
  JSObject* obj = nullptr;
  const JSClass* clasp = nullptr;
  uint32_t kind = 0;
  JSObject* proto = nullptr;
  // The keys are atoms and the symbols of private names.
  std::vector<std::pair<PropertyKey, JS::Value>> props;
  std::vector<std::pair<uint32_t, JS::Value>> elems;
  // The accessor properties whose keys are atoms.
  struct Accessor {
    JSAtom* name;
    JSObject* getter;
    JSObject* setter;
  };
  std::vector<Accessor> accessors;
};

constexpr uint32_t kHeapKindPlain = 1;
constexpr uint32_t kHeapKindArray = 2;
constexpr uint32_t kHeapKindFunction = 3;
// Typed arrays: kind 4, with the element kind's 1-based code (the
// compiler's TaKind order, same table as the ta_class rows in
// NightRuntime.cpp) in bits 4..7. No props/elements are transcribed --
// a TA's elements_ is its raw data, not a Value array.
constexpr uint32_t kHeapKindTypedArray = 4;
// Native functions: kind 5, identity only -- no props, no proto, so the
// walk still does not drag in the builtin graph. The reader names the
// native from the function's own atom, which is what lets a native held
// in a variable (`var hasOwn = Object.prototype.hasOwnProperty`) resolve.
constexpr uint32_t kHeapKindNativeFn = 5;

// The walk is unbounded: the oracle transcribes the whole reachable image.
// A missing entry reads as opaque, so a bound is not a soundness
// requirement, but a cap would silently starve the analysis on
// array-heavy setups.

// Only these classes are transcribed; everything else stays opaque. Native
// functions are recorded by identity alone (no props) so the walk does not
// drag in the whole builtin graph through their `.prototype` objects.
static uint32_t TaKindCode(js::Scalar::Type t) {
  // 1-based, the compiler's TaKind order (see NightRuntime.cpp's
  // kKindType and opsem::TaKind::ALL).
  switch (t) {
    case js::Scalar::Int8:
      return 1;
    case js::Scalar::Uint8:
      return 2;
    case js::Scalar::Uint8Clamped:
      return 3;
    case js::Scalar::Int16:
      return 4;
    case js::Scalar::Uint16:
      return 5;
    case js::Scalar::Int32:
      return 6;
    case js::Scalar::Uint32:
      return 7;
    case js::Scalar::Float32:
      return 8;
    case js::Scalar::Float64:
      return 9;
    default:
      return 0;
  }
}

uint32_t HeapKindOf(JSObject* obj) {
  if (obj->is<TypedArrayObject>()) {
    uint32_t code = TaKindCode(obj->as<TypedArrayObject>().type());
    return code ? kHeapKindTypedArray | (code << 4) : 0;
  }
  if (obj->is<JSFunction>()) {
    // Only user-tree functions: a self-hosted (or lazy) builtin's script is
    // not in the registration digest, so the reader could not walk it.
    JSFunction* fun = &obj->as<JSFunction>();
    if (fun->isInterpreted() && fun->hasBaseScript() &&
        !fun->isSelfHostedBuiltin()) {
      return kHeapKindFunction;
    }
    // Self-hosted builtins (`Object.prototype.hasOwnProperty`) count as
    // natives here: identity and name, never their script.
    return fun->isNativeFun() ||
                   (fun->isSelfHostedBuiltin() && fun->hasBaseScript())
               ? kHeapKindNativeFn
               : 0;
  }
  if (obj->is<PlainObject>()) {
    return kHeapKindPlain;
  }
  if (obj->is<ArrayObject>()) {
    return kHeapKindArray;
  }
  return 0;
}

// Add the initialized `let`, `const` and `class` bindings of `global`'s scripts to
// `props`, instead of the properties of the global that they shadow.
void AddGlobalLexicalBindings(
    GlobalObject* global, std::vector<std::pair<PropertyKey, JS::Value>>* props) {
  NativeObject& lexical = global->lexicalEnvironment();
  std::vector<std::pair<PropertyKey, JS::Value>> bindings;
  std::set<JSAtom*> names;
  for (ShapePropertyIter<NoGC> iter(lexical.shape()); !iter.done(); iter++) {
    if (!iter->isDataProperty() || !iter->key().isAtom()) {
      continue;
    }
    JSAtom* name = iter->key().toAtom();
    names.insert(name);
    const JS::Value& v = lexical.getSlot(iter->slot());
    if (!v.isMagic()) {
      bindings.emplace_back(iter->key(), v);
    }
  }
  props->erase(
      std::remove_if(props->begin(), props->end(),
                     [&](const auto& p) {
                       return p.first.isAtom() &&
                              names.count(p.first.toAtom()) != 0;
                     }),
      props->end());
  // The iteration is most-recent-first.
  props->insert(props->end(), bindings.rbegin(), bindings.rend());
}

}  // namespace

void js::night::NightReleaseSelfHostedRoots() {
  js_delete(gSelfHosted);
  gSelfHosted = nullptr;
}

bool js::night::NightSealSelfHostedAddresses() {
  if (!gSelfHosted) {
    return true;
  }
  const auto& scripts = gSelfHosted->scripts.get();
  MOZ_RELEASE_ASSERT(scripts.length() == gSelfHosted->offsets.size());
  for (size_t i = 0; i < scripts.length(); i++) {
    uint32_t addr = uint32_t(reinterpret_cast<uintptr_t>(scripts[i]));
    memcpy(&gSelfHosted->bytes[gSelfHosted->offsets[i]], &addr, sizeof(addr));
  }
  return true;
}

static bool gWizening = false;

bool js::night::NightWizening() { return gWizening; }

void js::night::NightSetWizening(bool on) {
  gWizening = on;
  // The fixed-slot floor of an object constructed while wizening, applied
  // through the engine's constructor `this` allocation hook.
  gNightHooks.minConstructorThisSlots = on ? uint32_t(kWizenThisSlots) : 0;
}

static JS::NightSource gSourceMode = JS::NightSource::Compressed;

static void SetDiscardSource(JS::Realm* realm, bool discard) {
  // The engine only lets embedders set this when they create the realm.
  const_cast<JS::RealmBehaviors&>(realm->behaviors()).setDiscardSource(discard);
}

void JS::NightSetSource(JSContext* cx, NightSource mode) {
  gSourceMode = mode;
  SetDiscardSource(cx->realm(), mode == NightSource::None);
}

// Apply the source mode to the scripts that exist: compress the sources that
// get smaller, and let the resumed program keep the sources that it compiles.
static bool FinishSources(JSContext* cx) {
  // The minimum of `ScriptSource::tryCompressOffThread`.
  constexpr size_t kMinLength = 256;
  if (gSourceMode == JS::NightSource::None) {
    for (RealmsIter realm(cx->runtime()); !realm.done(); realm.next()) {
      SetDiscardSource(realm, false);
    }
  }
  if (gSourceMode != JS::NightSource::Compressed) {
    return true;
  }
  JS::RootedVector<BaseScript*> scripts(cx);
  {
    gc::AutoSuppressGC nogc(cx);
    std::set<ScriptSource*> seen;
    for (ZonesIter zone(cx->runtime(), SkipAtoms); !zone.done(); zone.next()) {
      for (auto script = zone->cellIter<BaseScript>(); !script.done(); script.next()) {
        ScriptSource* source = script->scriptSource();
        if (!seen.insert(source).second) {
          continue;
        }
        ScriptSource::DataReader reader(source);
        if (reader.hasSourceText() && reader->hasUncompressedSource() &&
            reader->length() >= kMinLength && !scripts.append(script)) {
          return false;
        }
      }
    }
  }
  JS::Rooted<BaseScript*> script(cx);
  for (BaseScript* s : scripts) {
    script = s;
    // This returns false if the source wouldn't get smaller.
    (void)SynchronouslyCompressSource(cx, script);
    if (cx->isExceptionPending()) {
      return false;
    }
  }
  return true;
}

static bool CaptureHeap(JSContext* cx) {
  gWizening = false;
  night::NightRegistration& reg = night::gNightRegistration;
  if (reg.numRoots == 0) {
    return false;
  }
  JS::Rooted<GlobalObject*> global(cx, cx->global());
  if (!global) {
    return false;
  }

  // The top level may have created more functions and regexps. This allocates,
  // so it comes before the last GC.
  if (!night::NightRegisterLiveFunctions(cx) || !CaptureSelfHosted(cx)) {
    return false;
  }
  if (!CaptureRegexPrograms(cx) || !FinishSources(cx)) {
    return false;
  }

  // The last GC before the snapshot, and the only place a SHRINKING one
  // belongs: it tenures everything the setup built and compacts the image
  // the snapshot is about to freeze. Every address recorded BEFORE now is
  // re-derived from its traced copy immediately after
  // (`NightSealSnapshotAddresses`); everything recorded after -- this
  // function's own object addresses -- runs with no GC in between.
  JS::PrepareForFullGC(cx);
  JS::NonIncrementalGC(cx, JS::GCOptions::Shrink, JS::GCReason::API);
  if (!night::NightSealSnapshotAddresses(cx)) {
    return false;
  }

  // The primordial prototypes are described by the reader's builtin
  // abstractions, so a link to one is left null (transcription falls back to
  // the object's kind).
  JSObject* protoObject = global->maybeGetPrototype(JSProto_Object);
  JSObject* protoArray = global->maybeGetPrototype(JSProto_Array);
  JSObject* protoFunction = global->maybeGetPrototype(JSProto_Function);

  std::vector<NightHeapEntry> entries;
  // Scope -> (environment slot -> the value every live
  // activation holds).
  std::unordered_map<js::Scope*, std::unordered_map<uint32_t, JS::Value>>
      envSlots;
  std::unordered_map<JSObject*, size_t> seen;
  std::vector<JSObject*> worklist;

  // The global is not itself Plain-classed, but it is a property bag like
  // one: its own properties are the `Global(name)` bindings. Its entry also has
  // the initialized bindings of the global lexical environment.
  auto kindOf = [&](JSObject* obj) {
    return obj == global ? kHeapKindPlain : HeapKindOf(obj);
  };
  auto enqueue = [&](JSObject* obj) {
    if (!obj || seen.count(obj)) {
      return;
    }
    if (kindOf(obj) == 0) {
      return;
    }
    seen.emplace(obj, size_t(-1));
    worklist.push_back(obj);
  };

  {
    JS::AutoCheckCannotGC nogc;
    enqueue(global);
    // Object-literal gcthings are not reachable from the global, but their
    // property snapshots are what the literal-class seeding reads.
    for (size_t i = 0; i < night::NightAllScriptsLength(); i++) {
      JSScript* script = night::NightAllScriptAt(i);
      for (JS::GCCellPtr thing : script->gcthings()) {
        if (thing && thing.is<JSObject>()) {
          enqueue(&thing.as<JSObject>());
        }
      }
    }

    // Instances of the classes found so far that only other kinds of objects
    // refer to, such as the elements of a `Map`.
    auto enqueueInstances = [&] {
      constexpr size_t kMaxEntries = 1 << 16;
      for (auto kind : js::gc::ObjectAllocKinds()) {
        for (auto obj = cx->zone()->cellIterUnsafe<JSObject>(kind); !obj.done();
             obj.next()) {
          if (entries.size() + worklist.size() >= kMaxEntries) {
            return;
          }
          if (obj->is<PlainObject>() && obj->hasStaticPrototype() &&
              obj->staticPrototype() != protoObject &&
              seen.count(obj->staticPrototype())) {
            enqueue(obj);
          }
        }
      }
    };

    for (;;) {
      if (worklist.empty()) {
        enqueueInstances();
        if (worklist.empty()) {
          break;
        }
      }
      JSObject* obj = worklist.back();
      worklist.pop_back();

      NightHeapEntry entry;
      entry.obj = obj;
      entry.clasp = obj->getClass();
      entry.kind = kindOf(obj);
      if ((entry.kind & 0xf) == kHeapKindTypedArray ||
          entry.kind == kHeapKindNativeFn) {
        // The kind + clasp are the whole record: the analysis needs the
        // view's element kind for receiver homing (or a native's identity),
        // nothing else.
        seen[obj] = entries.size();
        entries.push_back(std::move(entry));
        continue;
      }
      NativeObject* nobj = &obj->as<NativeObject>();
      if (obj->hasStaticPrototype()) {
        JSObject* proto = obj->staticPrototype();
        if (proto != protoObject && proto != protoArray &&
            proto != protoFunction) {
          entry.proto = proto;
        }
      }

      // `slotsExact` (kind bit 8): the object's own properties are exactly
      // writable data properties of atoms and private names at slots 0..n-1,
      // all fixed, non-dictionary -- the precondition for the compiler to stamp this
      // image object with a SLOTS-carrying layout word (a skipped accessor or
      // other key shifts positions, so a props-list match alone is not
      // enough, and compiled code writes the slots). Bits 16 and up are the
      // number of properties for which that is true if later ones are ignored.
      bool slotsExact = !nobj->inDictionaryMode();
      js::Vector<uint32_t, 8, SystemAllocPolicy> propSlots;
      constexpr uint32_t kOtherSlot = UINT32_MAX;
      for (ShapePropertyIter<NoGC> iter(nobj->shape()); !iter.done(); iter++) {
        if (!iter->isDataProperty()) {
          slotsExact = false;
          if (iter->isAccessorProperty() && iter->key().isAtom()) {
            entry.accessors.push_back({iter->key().toAtom(),
                                       nobj->getGetter(*iter),
                                       nobj->getSetter(*iter)});
          }
          continue;
        }
        PropertyKey key = iter->key();
        if (!key.isAtom() && !key.isPrivateName()) {
          slotsExact = false;
          continue;
        }
        bool plain = iter->slot() < nobj->numFixedSlots() && iter->writable();
        slotsExact &= plain;
        if (!propSlots.append(plain ? iter->slot() : kOtherSlot)) {
          return false;
        }
        entry.props.emplace_back(key, nobj->getSlot(iter->slot()));
      }
      // ShapePropertyIter runs most-recent-first; the reader wants
      // definition order (it is also the slot order for shared shapes).
      std::reverse(entry.props.begin(), entry.props.end());
      if (obj == global) {
        slotsExact = false;
        AddGlobalLexicalBindings(global, &entry.props);
      }
      if (obj != global && !nobj->inDictionaryMode()) {
        std::reverse(propSlots.begin(), propSlots.end());
        uint32_t exact = 0;
        while (exact < propSlots.length() && propSlots[exact] == exact) {
          exact++;
        }
        entry.kind |= std::min(exact, 0xffffu) << 16;
        slotsExact &= exact == propSlots.length();
      }
      if (slotsExact) {
        entry.kind |= 0x100;
      }

      uint32_t initlen = nobj->getDenseInitializedLength();
      for (uint32_t i = 0; i < initlen; i++) {
        const JS::Value& v = nobj->getDenseElement(i);
        if (!v.isMagic()) {
          entry.elems.emplace_back(i, v);
        }
      }

      // Closure environments: the module pattern reaches every class
      // through a closure-captured alias (`var B = NS.Sub.b2AABB`), so
      // without these slot values the whole namespace resolution stops at
      // the first alias.
      if (obj->is<JSFunction>()) {
        JSObject* env = obj->as<JSFunction>().environment();
        for (int hops = 0; env && hops < 32; hops++) {
          // The body scope of a function, or a lexical scope.
          js::Scope* scope = nullptr;
          if (env->is<CallObject>()) {
            JSFunction& callee = env->as<CallObject>().callee();
            if (callee.hasBytecode()) {
              scope = callee.nonLazyScript()->bodyScope();
            }
          } else if (env->is<ScopedLexicalEnvironmentObject>()) {
            scope = &env->as<ScopedLexicalEnvironmentObject>().scope();
          }
          if (scope) {
            NativeObject& nenv = env->as<NativeObject>();
            auto& slots = envSlots[scope];
            uint32_t span = nenv.slotSpan();
            for (uint32_t i = 0; i < span; i++) {
              const JS::Value& v = nenv.getSlot(i);
              auto it = slots.find(i);
              if (it == slots.end()) {
                slots.emplace(i, v);
              } else if (it->second != v) {
                // Two live activations disagree: no single value to
                // report, so the slot reads as unknown.
                it->second = JS::MagicValue(JS_GENERIC_MAGIC);
              }
              if (v.isObject()) {
                enqueue(&v.toObject());
              }
            }
          }
          if (!env->is<EnvironmentObject>()) {
            break;
          }
          env = &env->as<EnvironmentObject>().enclosingEnvironment();
        }
      }
      enqueue(entry.proto);
      for (const auto& p : entry.props) {
        if (p.second.isObject()) {
          enqueue(&p.second.toObject());
        }
      }
      for (const auto& e : entry.elems) {
        if (e.second.isObject()) {
          enqueue(&e.second.toObject());
        }
      }
      for (const auto& a : entry.accessors) {
        enqueue(a.getter);
        enqueue(a.setter);
      }
      seen[obj] = entries.size();
      entries.push_back(std::move(entry));
    }
  }

  // Serialized heap-oracle table (read by the external tool):
  //   u32 count, per entry: u32 objAddr, u32 claspAddr, u32 kind,
  //     u32 protoAddr (0 = none/primordial),
  //     u32 numProps, per prop: u32 atomAddr (or the address of a private
  //     name's symbol, with the low bit set), u32 valueLow, u32 valueHigh,
  //     u32 numElems, per elem: u32 index, u32 valueLow, u32 valueHigh,
  //     u32 numAccessors, per accessor: u32 atomAddr, u32 getterAddr,
  //     u32 setterAddr (0 = none)
  // Leaked by design: the address is recorded in the registration block and
  // must survive into the snapshot.
  auto* bytes = js_new<std::vector<uint8_t>>();
  if (!bytes) {
    return false;
  }
  auto appendValue = [&](const JS::Value& v) {
    uint64_t bits = v.asRawBits();
    AppendU32(*bytes, uint32_t(bits));
    AppendU32(*bytes, uint32_t(bits >> 32));
  };
  AppendU32(*bytes, uint32_t(entries.size()));
  for (const NightHeapEntry& e : entries) {
    AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(e.obj)));
    AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(e.clasp)));
    AppendU32(*bytes, e.kind);
    AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(e.proto)));
    AppendU32(*bytes, uint32_t(e.props.size()));
    for (const auto& p : e.props) {
      // The low bit tells a symbol from an atom.
      AppendU32(*bytes, p.first.isAtom()
                            ? uint32_t(reinterpret_cast<uintptr_t>(p.first.toAtom()))
                            : uint32_t(reinterpret_cast<uintptr_t>(
                                  p.first.toSymbol())) | 1);
      appendValue(p.second);
    }
    AppendU32(*bytes, uint32_t(e.elems.size()));
    for (const auto& el : e.elems) {
      AppendU32(*bytes, el.first);
      appendValue(el.second);
    }
    AppendU32(*bytes, uint32_t(e.accessors.size()));
    for (const auto& a : e.accessors) {
      AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(a.name)));
      AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(a.getter)));
      AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(a.setter)));
    }
  }
  AppendU32(*bytes, uint32_t(envSlots.size()));
  for (const auto& [scope, slots] : envSlots) {
    AppendU32(*bytes, uint32_t(reinterpret_cast<uintptr_t>(scope)));
    AppendU32(*bytes, uint32_t(slots.size()));
    for (const auto& [slot, v] : slots) {
      AppendU32(*bytes, slot);
      appendValue(v);
    }
  }
  reg.heapObjects = uint32_t(reinterpret_cast<uintptr_t>(bytes->data()));
  reg.heapObjectsLen = uint32_t(bytes->size());
  reg.globalObject = uint32_t(reinterpret_cast<uintptr_t>(global.get()));
#ifdef NIGHTMONKEY_DEBUG
  fprintf(stderr, "night: heap oracle: %zu objects transcribed\n",
          entries.size());
#endif
  return true;
}

#ifdef __wasi__
// Zero the free blocks of the malloc heap and the free part of the nursery, so
// that their old contents, mostly the parser's, don't become part of the
// snapshot.
//
// For the malloc heap, this allocates the free blocks, clears them and frees
// them again. dlmalloc only grows the memory for a request that no free block
// can hold, which happens once, by 128 KB. From then on, a block past the old
// end means that all free blocks of that size are taken.
static void ClearFreedMemory(JSContext* cx) {
  struct Block {
    Block* next;
  };
  uint32_t position = 0;
  uint32_t nurseryEnd = 0;
  js::night::NightNurseryAddresses(cx, &position, &nurseryEnd);
  if (position) {
    auto* from = *reinterpret_cast<char**>(position);
    memset(from, 0, *reinterpret_cast<char**>(nurseryEnd) - from);
  }

  Block* taken = nullptr;
  uintptr_t end = __builtin_wasm_memory_size(0) * uintptr_t(65536);
  for (size_t size = 32 * 1024; size >= 32; size /= 2) {
    for (;;) {
      auto* block = static_cast<Block*>(malloc(size));
      if (!block) {
        break;
      }
      memset(static_cast<void*>(block), 0, malloc_usable_size(block));
      block->next = taken;
      taken = block;
      if (reinterpret_cast<uintptr_t>(block) >= end) {
        break;
      }
    }
  }
  while (taken) {
    Block* block = taken;
    taken = block->next;
    block->next = nullptr;
    // Without this, the compiler removes the stores to a block about to be freed.
    asm volatile("" : : "r"(block) : "memory");
    free(block);
  }
}
#endif

bool js::NightSnapshotCaptureHeap(JSContext* cx) {
  // The tables that this builds are freed when it returns.
  bool ok = CaptureHeap(cx);
#ifdef __wasi__
  ClearFreedMemory(cx);
#endif
  return ok;
}
