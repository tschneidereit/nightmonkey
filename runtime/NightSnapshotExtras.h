/* -*- Mode: C++; tab-width: 8; indent-tabs-mode: nil; c-basic-offset: 2 -*-
 * vim: set ts=8 sts=2 et sw=2 tw=80: */

#ifndef night_runtime_NightSnapshotExtras_h
#define night_runtime_NightSnapshotExtras_h

#include <stdint.h>
#include <vector>

#include "js/GCVector.h"
#include "js/TypeDecls.h"

namespace js {
namespace night {

// Resolve the self-hosted allowlist against the live global, delazify each
// tree, and append it to the registration digest. Outputs the resolved
// scripts and their dotted paths (parallel vectors).
bool ResolveSelfHostedRoots(JSContext* cx,
                            JS::MutableHandleVector<JSScript*> shScripts,
                            std::vector<const char*>& shPaths);

}  // namespace night
}  // namespace js

#endif  // night_runtime_NightSnapshotExtras_h
