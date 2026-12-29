/* -*- Mode: C++; tab-width: 2; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#include "runtime/NightHooks.h"

#include <algorithm>

#include "gc/Tracer.h"
#include "js/Vector.h"
#include "runtime/Night.h"
#include "runtime/NightContext.h"
#include "runtime/NightEntry.h"
#include "runtime/NightEnv.h"
#include "runtime/NightObjectWord.h"
#include "runtime/NightRegExp.h"
#include "runtime/NightRegistration.h"
#include "runtime/NightStack.h"
#include "vm/GeneratorObject.h"
#include "vm/Interpreter.h"
#include "vm/JSFunction.h"
#include "vm/JSScript.h"
#include "vm/NativeObject.h"

#include "vm/BytecodeIterator-inl.h"
#include "vm/BytecodeLocation-inl.h"

using namespace js;
using namespace js::night;

static uint32_t BumpSiteOf(JS::ExternalObjectMutation why) {
  switch (why) {
    case JS::ExternalObjectMutation::ToDictionary:
      return NightBumpSite::ToDictionary;
    case JS::ExternalObjectMutation::ChangeProperty:
      return NightBumpSite::ChangeProperty;
    case JS::ExternalObjectMutation::ChangeCustomDataProp:
      return NightBumpSite::ChangeCustomDataProp;
    case JS::ExternalObjectMutation::RemoveProperty:
      return NightBumpSite::RemoveProperty;
    case JS::ExternalObjectMutation::FreezeOrSeal:
      return NightBumpSite::FreezeOrSeal;
    case JS::ExternalObjectMutation::Swap:
      return NightBumpSite::ObjectSwap;
    case JS::ExternalObjectMutation::ObjectFlagChange:
      return NightBumpSite::ObjectFlagChange;
    case JS::ExternalObjectMutation::StoredValue:
      return NightBumpSite::StoredValue;
  }
  return 0;
}

// NightMonkey keeps its state process-wide (one runtime per wasm instance),
// so the per-context state is unused; the slot is there for a tier that
// keeps state per context.
// The tier's per-context state (NightStack.h): the context's value stack.
// A context whose state cannot be made (or whose stack region cannot) runs
// no compiled code: every entry checks for it.
static void NightDestroyContext(JSContext* cx, void* state) {
  auto* s = static_cast<nightrt::NightContextState*>(state);
  // The module's tables outlive this context's heap (JS::NightClearCaches).
  // The engine calls this hook before it tears the heap down, with the
  // state still attached.
  if (s->runtime && nightrt::NightStateOf(cx) == s) {
    JS::NightClearCaches(cx);
    NightReleaseRoots();
  }
  if (s->runtime) {
    js::night::DeleteNightRuntimeState(s->runtime);
  }
  js_delete(s);
}

static void* NightNewContext(JSContext* cx) {
  auto* state = js_new<nightrt::NightContextState>();
  if (!state) {
    return nullptr;
  }
  state->runtime = js::night::NewNightRuntimeState();
  if (!state->stack.valid() || !state->runtime) {
    NightDestroyContext(cx, state);
    return nullptr;
  }
  return state;
}

extern "C" void NightCensusTraceConstructing(uint32_t oldWord,
                                             uint32_t newWord, uint32_t site);

static void ObjectDemoted(JSContext* cx, JSObject* obj, uintptr_t oldWord,
                          JS::ExternalObjectMutation why) {
  NightNoteDemotion(oldWord, BumpSiteOf(why));
  NightCensusTraceConstructing(oldWord, obj->externalWord(), BumpSiteOf(why));
}

static void PropertyAdded(JSContext* cx, NativeObject* obj, JS::PropertyKey id,
                          uint32_t slot, uint32_t numFixedSlots) {
  NightAddPropCheck(obj, id, slot, numFixedSlots);
}

static void GlobalKeyChanged(JSContext* cx, JS::PropertyKey id) {
  NightGlobalKeyBlow(id);
}

static void GlobalDataStored(JSContext* cx, JS::PropertyKey id,
                             uint64_t valueBits) {
  NightGlobalDataStore(id, valueBits);
}

static void GlobalLexicalShadowAdded(JSContext* cx, uint64_t idBits) {
  night_runtime_global_lexical_shadow_added(uintptr_t(idBits));
}

static void ObjectFuseInvalidated(JSContext* cx, js::ObjectFuse* fuse,
                                  uint32_t propSlot) {
  NightObjectFuseInvalidated(fuse, propSlot);
}

static JS::ExternalEnterStatus Convert(EnterNightStatus status) {
  switch (status) {
    case EnterNightStatus::Error:
      return JS::ExternalEnterStatus::Error;
    case EnterNightStatus::Ok:
      return JS::ExternalEnterStatus::Ok;
    case EnterNightStatus::NotEntered:
      break;
  }
  return JS::ExternalEnterStatus::NotEntered;
}

static JS::ExternalEnterStatus EnterScript(JSContext* cx, RunState& state) {
  return Convert(MaybeEnterNight(cx, state));
}

static JS::ExternalEnterStatus EnterCall(JSContext* cx, const CallArgs& args,
                                         JSScript* script, bool constructing) {
  return Convert(MaybeEnterNight(cx, args, script, constructing));
}

static bool IsForeignGenerator(JSContext* cx, AbstractGeneratorObject* gen) {
  return IsNightResumable(gen);
}

static JS::ExternalEnterStatus ResumeGenerator(
    JSContext* cx, JS::Handle<AbstractGeneratorObject*> gen,
    JS::HandleValue arg, JS::HandleValue resumeKind,
    JS::MutableHandleValue rval) {
  return Convert(EnterNightResume(cx, gen, arg, resumeKind, rval));
}

static void TraceRoots(JSContext* cx, JSTracer* trc) {
  // The AOT value stack is the sole root region for compiled frames (their
  // args/this/locals/operands are boxed JS::Values living there, not in the
  // GC heap); the engine calls this on every GC, minor and major, so a
  // nursery collection forwards the nursery pointers it holds.
  if (nightrt::NightContextState* state = nightrt::NightStateOf(cx)) {
    state->stack.trace(trc);
    for (nightrt::AutoEntryFrame* entry = state->entryFrame; entry;
         entry = entry->prev()) {
      entry->trace(trc);
    }
    // Saved frames are tenured.
    if (!trc->isTenuringTracer()) {
      for (nightrt::NightWalkedFrame& f : state->walkedFrames) {
        if (f.saved) {
          TraceRoot(trc, &f.saved, "aot-walked-saved-frame");
        }
      }
    }
  }
}

static void SourceAssigned(JSContext* cx) { NightBlowDynamicCodeFuse(); }

// Whether the script's locals start after all actuals instead of after the
// formals. The same condition as `layout::reads_actuals` in the compiler.
static bool ReadsActuals(JSScript* script) {
  if (script->needsArgsObj() && script->hasMappedArgsObj()) {
    return true;
  }
  for (const BytecodeLocation& loc : AllBytecodesIterable(script)) {
    if (loc.is(JSOp::Arguments) || loc.is(JSOp::Rest) ||
        loc.is(JSOp::GetActualArg)) {
      return true;
    }
  }
  return false;
}

// The script of a compiled frame. The first slot holds the callee, or the
// script itself for global code.
static JSScript* FrameScript(const JS::Value& slot) {
  if (slot.isPrivateGCThing()) {
    return static_cast<JSScript*>(slot.toGCThing());
  }
  if (!slot.isObject() || !slot.toObject().is<JSFunction>()) {
    return nullptr;
  }
  JSFunction& fun = slot.toObject().as<JSFunction>();
  return fun.hasBytecode() ? fun.nonLazyScript() : nullptr;
}

// The fields of a site word (`SiteWord` in compiler/src/wasm/baseline/layout.rs).
static constexpr uint32_t kSitePcShift = 2;
static constexpr uint32_t kSiteOffsetShift =
    kSitePcShift + Night_siteWordPcBits;
static constexpr uint32_t kSiteArgcShift =
    kSiteOffsetShift + Night_siteWordOffsetBits;
static_assert(kSiteArgcShift + Night_siteWordArgcBits <= 52,
              "a site word must be a double Value that isn't a pointer");

static uint32_t SiteField(uint64_t word, uint32_t shift, uint32_t bits) {
  return uint32_t((word >> shift) & ((uint64_t(1) << bits) - 1));
}

// What the stack walk stores in place of the site word of the frame at `index` in
// `walkedFrames`. Script can't make such a Value, and the payload is larger than
// that of any other magic Value in a frame.
static JS::Value WalkedMark(size_t index) {
  return JS::MagicValueUint32(uint32_t(1) << 31 | uint32_t(index));
}

// Whether the frame at `index` is still in the call that it was in when it was
// marked. If it is live, so are its callers, which wait for it, so they are in the
// same calls too. If it isn't live, its slot is above the top or was written
// since: the GC requires that live code writes every slot below the top.
static bool StillWalked(nightrt::NightContextState* state, size_t index) {
  uint32_t site = state->walkedFrames[index].site;
  const JS::Value* base = state->stack.base();
  return site < size_t(state->stack.top() - base) &&
         base[site].asRawBits() == WalkedMark(index).asRawBits();
}

// Forgets the newest walked frame. Its site word is put back if nothing has
// overwritten the mark, so that a later walk can find the frame again.
static void ForgetWalkedFrame(nightrt::NightContextState* state) {
  size_t index = state->walkedFrames.length() - 1;
  const nightrt::NightWalkedFrame& f = state->walkedFrames[index];
  JS::Value& slot = state->stack.base()[f.site];
  if (slot.asRawBits() == WalkedMark(index).asRawBits()) {
    slot = JS::Value::fromRawBits(f.word);
  }
  state->walkedFrames.popBack();
}

// Walks a run of compiled frames from the one at `sp`, and adds and marks them.
// Each frame's site word has its current pc and, if it called another compiled
// frame, that frame's position.
static void WalkRun(nightrt::NightContextState* state,
                    nightrt::AutoEntryFrame* entry, size_t sp, size_t argc) {
  // Positions are slot indices, so that an invalid one can be detected before
  // forming a pointer.
  JS::Value* base = state->stack.base();
  size_t top = state->stack.top() - base;
  while (sp < top) {
    JSScript* script = FrameScript(base[sp]);
    if (!script) {
      return;
    }
    size_t nargs = script->function() ? script->function()->nargs() : 0;
    size_t vp = sp;
    if (argc > nargs && ReadsActuals(script)) {
      vp += argc - nargs;
    }
    size_t site = vp + 2 + nargs;
    if (site >= top) {
      return;
    }
    if (!base[site].isDouble()) {
      return;
    }
    uint64_t word = base[site].asRawBits();
    if (!(word & 1) ||
        !state->walkedFrames.append(nightrt::NightWalkedFrame{
            entry, uint32_t(sp), uint32_t(vp), uint32_t(site), word,
            nullptr})) {
      return;
    }
    base[site] = WalkedMark(state->walkedFrames.length() - 1);
    size_t offset = SiteField(word, kSiteOffsetShift, Night_siteWordOffsetBits);
    if (!(word & 2) || offset == 0) {
      return;
    }
    sp = vp + offset;
    argc = SiteField(word, kSiteArgcShift, Night_siteWordArgcBits);
  }
}

// Updates `walkedFrames`. The time depends on the number of frames that were
// left or entered since the last walk, not on the depth of the stack.
static void WalkFrames(nightrt::NightContextState* state) {
  auto& walked = state->walkedFrames;
  JS::Value* base = state->stack.base();
  while (!walked.empty()) {
    size_t last = walked.length() - 1;
    if (StillWalked(state, last) && (last == 0 || StillWalked(state, last - 1))) {
      break;
    }
    ForgetWalkedFrame(state);
  }
#ifdef DEBUG
  for (size_t i = 0; i < walked.length(); i++) {
    MOZ_ASSERT(StillWalked(state, i));
    MOZ_ASSERT(FrameScript(base[walked[i].sp]));
  }
#endif

  nightrt::AutoEntryFrame* last = walked.empty() ? nullptr : walked.back().entry;
  Vector<nightrt::AutoEntryFrame*, 16, SystemAllocPolicy> entries;
  for (nightrt::AutoEntryFrame* entry = state->entryFrame; entry != last;
       entry = entry->prev()) {
    if (!entry) {
      // Not reached, because the entry of a live frame is live.
      MOZ_ASSERT_UNREACHABLE("walked frame of an entry that was left");
      while (!walked.empty()) {
        ForgetWalkedFrame(state);
      }
      return;
    }
    if (!entries.append(entry)) {
      return;
    }
  }
  if (last) {
    const nightrt::NightWalkedFrame f = walked.back();
    size_t offset =
        SiteField(f.word, kSiteOffsetShift, Night_siteWordOffsetBits);
    if ((f.word & 2) && offset != 0) {
      WalkRun(state, last, f.vp + offset,
              SiteField(f.word, kSiteArgcShift, Night_siteWordArgcBits));
    }
  }
  while (!entries.empty()) {
    nightrt::AutoEntryFrame* entry = entries.popCopy();
    WalkRun(state, entry, entry->frame() - base, entry->argc());
  }
}

static void ForEachFrame(JSContext* cx, size_t skip,
                         bool (*frame)(void* closure,
                                       const JS::ExternalTierFrame& f),
                         void* closure) {
  nightrt::NightContextState* state = nightrt::NightStateOf(cx);
  if (!state) {
    return;
  }
  WalkFrames(state);
  auto& walked = state->walkedFrames;
  const JS::Value* base = state->stack.base();
  size_t end = walked.length() - std::min(skip, walked.length());
  for (size_t i = end; i-- > 0;) {
    const nightrt::NightWalkedFrame& w = walked[i];
    JS::ExternalTierFrame f{
        FrameScript(base[w.sp]),
        SiteField(w.word, kSitePcShift, Night_siteWordPcBits),
        w.entry->activation()};
    f.index = uint32_t(i);
    f.saved = w.saved;
    if (i == 0 || walked[i - 1].entry != w.entry) {
      w.entry->reportAsyncStack(&f);
    }
    if (!frame(closure, f)) {
      return;
    }
  }
}

static void SetSavedFrame(JSContext* cx, uint32_t index,
                          js::SavedFrame* saved) {
  auto& walked = nightrt::NightStateOf(cx)->walkedFrames;
  if (index < walked.length()) {
    walked[index].saved = saved;
  }
}

JS::ExternalCompilerHooks js::night::gNightHooks = {
    /* newContext */ NightNewContext,
    /* destroyContext */ NightDestroyContext,
    /* objectDemoted */ ObjectDemoted,
    /* storeClearMask */ kStoreClearMask,
    /* storeNonNumberClearMask */ kStoreNonNumberClearMask,
    /* propertyAdded */ PropertyAdded,
    /* shapeForAdd */ NightShapeForAdd,
    /* globalKeyChanged */ GlobalKeyChanged,
    /* globalDataStored */ GlobalDataStored,
    /* globalLexicalShadowAdded */ GlobalLexicalShadowAdded,
    /* objectFuseInvalidated */ ObjectFuseInvalidated,
    /* enterScript */ EnterScript,
    /* enterCall */ EnterCall,
    /* isForeignGenerator */ IsForeignGenerator,
    /* resumeGenerator */ ResumeGenerator,
    /* traceRoots */ TraceRoots,
    /* sourceAssigned */ SourceAssigned,
    /* minConstructorThisSlots */ 0,
    /* forEachFrame */ ForEachFrame,
    /* setSavedFrame */ SetSavedFrame,
    /* regexpMatch */ irregexp::TryNightRegexMatch,
};

void js::night::NightInstallHooks(JSRuntime* rt) {
  JS::SetExternalCompilerHooks(rt, &gNightHooks);
}
