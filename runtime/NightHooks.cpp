/* -*- Mode: C++; tab-width: 2; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#include "runtime/NightHooks.h"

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

// Each entry starts a run of compiled frames. Each frame's site word
// (`SiteWord` in compiler/src/wasm/baseline/layout.rs) has its current pc and,
// if it called another compiled frame, that frame's position.
static void ForEachFrame(JSContext* cx, size_t skip,
                         bool (*frame)(void* closure,
                                       const JS::ExternalTierFrame& f),
                         void* closure) {
  nightrt::NightContextState* state = nightrt::NightStateOf(cx);
  if (!state) {
    return;
  }
  constexpr uint32_t pcShift = 2;
  constexpr uint32_t offsetShift = pcShift + Night_siteWordPcBits;
  constexpr uint32_t argcShift = offsetShift + Night_siteWordOffsetBits;
  static_assert(argcShift + Night_siteWordArgcBits <= 52,
                "a site word must be a double Value that isn't a pointer");
  auto field = [](uint64_t word, uint32_t shift, uint32_t bits) {
    return size_t((word >> shift) & ((uint64_t(1) << bits) - 1));
  };

  // Positions are slot indices, so that an invalid one can be detected before
  // forming a pointer.
  const JS::Value* base = state->stack.base();
  size_t top = state->stack.top() - base;
  Vector<JS::ExternalTierFrame, 32, SystemAllocPolicy> run;
  for (nightrt::AutoEntryFrame* entry = state->entryFrame; entry;
       entry = entry->prev()) {
    run.clear();
    size_t sp = entry->frame() - base;
    size_t argc = entry->argc();
    while (sp < top) {
      JSScript* script = FrameScript(base[sp]);
      if (!script) {
        break;
      }
      size_t nargs = script->function() ? script->function()->nargs() : 0;
      size_t vp = sp;
      if (argc > nargs && ReadsActuals(script)) {
        vp += argc - nargs;
      }
      size_t site = vp + 2 + nargs;
      if (site >= top) {
        break;
      }
      uint64_t word = base[site].asRawBits();
      if (!(word & 1)) {
        break;
      }
      uint32_t pc = field(word, pcShift, Night_siteWordPcBits);
      if (!run.append(
              JS::ExternalTierFrame{script, pc, entry->activation()})) {
        break;
      }
      size_t offset = field(word, offsetShift, Night_siteWordOffsetBits);
      if (!(word & 2) || offset == 0) {
        break;
      }
      sp = vp + offset;
      argc = field(word, argcShift, Night_siteWordArgcBits);
    }
    while (!run.empty()) {
      if (skip > 0) {
        skip--;
        run.popBack();
        continue;
      }
      if (!frame(closure, run.popCopy())) {
        return;
      }
    }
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
    /* setSavedFrame */ [](JSContext*, uint32_t, js::SavedFrame*) {},
    /* regexpMatch */ irregexp::TryNightRegexMatch,
};

void js::night::NightInstallHooks(JSRuntime* rt) {
  JS::SetExternalCompilerHooks(rt, &gNightHooks);
}
