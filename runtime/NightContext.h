/* -*- Mode: C++; tab-width: 2; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

// The tier's per-context state: what the ExternalCompilerHooks newContext
// hook makes for each JSContext (and destroyContext frees), reached through
// JSContext::getExternalCompilerState. Everything a context's compiled code
// and runtime helpers keep between calls belongs here, not in a global.

#ifndef night_runtime_NightContext_h
#define night_runtime_NightContext_h

#include "mozilla/Assertions.h"

#include <stdint.h>

#include "js/ExternalCompilerHooks.h"
#include "js/Vector.h"
#include "runtime/NightStack.h"
#include "vm/JSContext.h"  // JSContext::getExternalCompilerState

class JSLinearString;

namespace js {
class RegExpShared;

namespace night {
// runtime/NightRuntime.cpp's state: its caches, tables and flags.
struct NightRuntimeState;
NightRuntimeState* NewNightRuntimeState();
void DeleteNightRuntimeState(NightRuntimeState* state);
}  // namespace night

namespace nightrt {

// A successful exec() the compiled call's leaf decided (NightRegExpLeaf):
// its match pairs, so the generic path that builds the result object need
// not run the matcher again. Valid for the same shared, input and start
// position, while no GC has run (the pointers identify the objects only until
// one may move or free them).
struct NightLeafMatch {
  static constexpr uint32_t kMaxPairs = 16;
  RegExpShared* shared = nullptr;
  JSLinearString* input = nullptr;
  uint64_t gcNumber = 0;
  uint32_t start = 0;
  uint32_t pairCount = 0;  // 0: nothing cached
  int32_t pairs[2 * kMaxPairs] = {};
};

class AutoEntryFrame;

// A compiled frame that a stack walk found (`ForEachFrame`). Positions are slot
// indices on the value stack.
struct NightWalkedFrame {
  AutoEntryFrame* entry;
  uint32_t sp;
  uint32_t vp;
  // The position of the site word, and the word, in whose place there is a mark.
  uint32_t site;
  uint64_t word;
  // The engine's saved frame for this frame and its callers, or null.
  js::SavedFrame* saved;
};

struct NightContextState {
  // The property-IC region's base (NightEnvDesc::propicPtr), at offset 0:
  // compiled code loads it from the state it reaches through its context
  // (JSContext::offsetOfExternalCompilerState) and addresses each site's
  // ways relative to it.
  uint32_t propIcBase = 0;
  NightStack stack;
  NightLeafMatch leafMatch;
  // The innermost entry from the engine into compiled code.
  AutoEntryFrame* entryFrame = nullptr;
  // The frames of the last stack walk, oldest first. The next one starts from
  // those that are still in the same call.
  Vector<NightWalkedFrame, 0, SystemAllocPolicy> walkedFrames;
  js::night::NightRuntimeState* runtime = nullptr;
};

// Null when the context has no state (the hooks are not installed, or the
// state could not be allocated): no compiled code runs on such a context.
inline NightContextState* NightStateOf(JSContext* cx) {
  return static_cast<NightContextState*>(cx->getExternalCompilerState());
}

// The context's value stack. Only for a context that runs compiled code
// (whose state exists: every entry checks NightStateOf first).
inline NightStack& TheNightStackInline(JSContext* cx) {
  NightContextState* state = NightStateOf(cx);
  MOZ_ASSERT(state);
  return state->stack;
}

// Records an entry from the engine into a compiled body, for `ForEachFrame` in
// NightHooks.cpp. `frame` is the base of the body's frame on the value stack
// and `argc` the count of its actuals. Like an `Activation`, it takes over the
// async stack that the context has for new activations.
class MOZ_RAII AutoEntryFrame {
  NightContextState* state_;
  AutoEntryFrame* prev_;
  JS::Value* frame_;
  js::Activation* activation_;
  uint32_t argc_;
  // `asyncStack_` and `asyncCallIsExplicit_` are set only if this isn't null.
  const char* asyncCause_;
  js::SavedFrame* asyncStack_;
  bool asyncCallIsExplicit_;
  JSContext* cx_;

  void takeAsyncStack();
  void restoreAsyncStack();

 public:
  AutoEntryFrame(JSContext* cx, JS::Value* frame, uint32_t argc)
      : state_(NightStateOf(cx)),
        prev_(state_->entryFrame),
        frame_(frame),
        activation_(cx->activation()),
        argc_(argc) {
    state_->entryFrame = this;
    cx_ = cx;
    asyncCause_ = cx->asyncCauseForNewActivations;
    if (MOZ_UNLIKELY(asyncCause_)) {
      takeAsyncStack();
    }
  }
  ~AutoEntryFrame() {
    state_->entryFrame = prev_;
    if (MOZ_UNLIKELY(asyncCause_)) {
      restoreAsyncStack();
    }
  }

  void trace(JSTracer* trc);
  // Adds the async stack to the oldest frame of this entry.
  void reportAsyncStack(JS::ExternalTierFrame* f) const {
    if (asyncCause_) {
      f->asyncStack = asyncStack_;
      f->asyncCause = asyncCause_;
      f->asyncCallIsExplicit = asyncCallIsExplicit_;
    }
  }

  AutoEntryFrame* prev() const { return prev_; }
  JS::Value* frame() const { return frame_; }
  js::Activation* activation() const { return activation_; }
  uint32_t argc() const { return argc_; }
};

}  // namespace nightrt
}  // namespace js

#endif  // night_runtime_NightContext_h
