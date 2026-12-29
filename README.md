# NightMonkey: AOT JavaScript-to-WebAssembly compilation

**NightMonkey** is an ahead-of-time JS-to-Wasm compilation tier layered
on top of SpiderMonkey. NIGHT expands to *Nonlocal Inference with Guiding
Heuristics for Types*: an optimistic whole-program type analysis guides
code generation, with dynamic guards for correctness. (The night monkey,
genus *Aotus*, is the only truly nocturnal monkey: it does its work in
the night, before the program runs during the day.)

Each JS function's bytecode is compiled to a WebAssembly function that
runs alongside the runtime compiled to Wasm. There are two modes of use:

- **Snapshot** (the shipping flow): the `nightmonkey` host binary drives
  Wizer in-process to snapshot the runtime plus loaded user program (or
  processes an existing Wizer snapshot), reads out JS bytecode and heap
  objects (such as prototype objects), and rewrites that snapshot with
  compiled bodies.
- **In-process** (the testing flow): the JS shell compiled to Wasm runs
  under `wasm-jit-runner` and, with `--night-inprocess`, asks it to compile
  its script tree (one hostcall). The runner walks the shell's live heap,
  runs the compiler natively, and injects the bodies into the running
  instance. A drop-in shell for jit-tests.

NightMonkey has a two-part structure: an *optimistic static type
analysis* and a *guard-based codegen backend*. The idea is that we:

1. "Predict" types statically, using a model of JavaScript semantics
   that is intentionally optimistic (elides corner-cases). We call this
   the "likelier-types analysis" (in a nod to the initial version of the
   analysis, the "likely-types analysis"; this one is a little better).

2. Generate an optimistic Wasm body for a given JS function bytecode
   body, using those predicted types.

3. Insert dynamic guards checking those assumptions, with fallbacks to a
   fully generic (but still compiled!) Wasm body.

The *key constraint* that NightMonkey adheres to, and attempts to solve:
we cannot derive type information, or any other profiling information,
by observing a running program. In other words, unlike the standard JIT
approach based on the "JIT hypothesis" (that a warmed-up program will
reach a steady state with stable types, which we can then specialize
for), we must decide any specialization we will do ahead-of-time, based
on whatever analysis or heuristics we can come up with. The thing we
permit ourselves in return is much more analysis time: unlike a JIT
engine, we do not need to compile in milliseconds.

NightMonkey performs its analysis using a whole-program, call-sensitive,
points-to (heap abstraction) + callgraph analysis, over a lattice that
is a hybrid of a Steensgaard (union-find-based) and capped Andersen
(points-to-set/membership-based) design.

Codegen using the types that come out of this analysis has two tiers: MIR,
which compiles only the optimistic path, and baseline, a fully generic
body. A failed guard in MIR code exits to the baseline body at that point,
and baseline re-enters MIR at loop headers.

## Layout

| Path | Contents |
|---|---|
| `compiler/` | The compiler crate (`night-compiler`). |
| `compiler/src/source.rs` | The `Source` object graph: the sole input to the compiler. |
| `compiler/src/bytecode.rs` | Bytecode parser and `OpcodeVisitor`. |
| `compiler/src/opcodes/` | The `JSOp` enum, lengths and stack effects, generated from the engine's `vm/Opcodes.h` by `scripts/gen_opcodes.py` and checked in per engine version (`ff147.rs`, ...); a cargo feature of the same name selects one. |
| `compiler/src/options.rs` | `Options`/`Diagnostics`: the entire configuration surface. |
| `compiler/src/likelier/` | The speculative likely-types analysis (`scan`/`heap`/`calls`/`engine`/`emit`/`dump`). |
| `compiler/src/opsem.rs` | Interval algebra and op semantics; the vocabulary shared by analysis and codegen. |
| `compiler/src/facts.rs` | `LikelyFacts`: the analysis-to-codegen fact contract. |
| `compiler/src/mir/` | MIR: the typed SSA IR, its validator and optimizer (`docs/MIR.md`). |
| `compiler/src/wasm/mir/` | The MIR tier: building MIR from bytecode, lowering it to Wasm, inlining, plus the shared ABI constants (`abi.rs`), class-word rules (`stamp.rs`) and out-of-line runtime helpers (`helpers.rs`). |
| `compiler/src/wasm/baseline/` | The baseline tier: the generic one-op-at-a-time lowering MIR exits to (`docs/BASELINE.md`). |
| `compiler/src/wasm/translate.rs` | Shared translation substrate: `Helpers`/`AtomTable`/`Outcome`/ctx types, layout constants. |
| `compiler/src/wasm/regex.rs`, `regex/` | The regex AOT compiler (irregexp bytecode to Wasm matchers), with a bytecode decoder for each engine version. |
| `compiler/src/wasm/mod.rs` | The `layout_env` / `translate_all` seams: analysis prepass, reserved linear-memory region layout, body translation, table patching. |
| `compiler/src/wasm/inprocess.rs` | In-process batch builder, run by `wasm-jit-runner`'s `night_compile` hostcall. |
| `runtime/` | The night runtime: `NightRuntime.cpp` is the `night_runtime_*` C ABI generated code calls, in front of the engine halves it forwards to -- `NightOps.cpp` (bytecode ops), `NightInlineCaches.cpp` (property-cache populate and replay), `NightInlineHeap.cpp` (inline allocation, write barriers, and the baked-layout asserts), `NightGenerator.cpp`, `NightRegExp.cpp`. `NightEntry.cpp` is the other direction: entering compiled bodies. `NightHooks.cpp` is the engine's external compiler hook table (see `docs/INTEGRATION.md`). Plus the value stack and snapshot registration/activation/capture. Built against SpiderMonkey's private headers. |
| `shell/` | `nightshell.cpp`: the NightMonkey wasm shell, SpiderMonkey's shell (`libjsshell`) with the hooks installed and the `--night-snapshot` / `--night-inprocess` flows. |
| `spidermonkey/` | The mozconfig that builds SpiderMonkey the way NightMonkey needs it. |
| `scripts/` | `build-spidermonkey.sh`, `run-jit-tests.sh`, `run-jstests.sh`, and the harness shell wrapper template. |
| `tests/` | The jit-test and jstests exclusion lists for the AOT lane. |
| `snapshot/` | Snapshot/live-heap reader crate (`night-snapshot`): parses the registration block and walks the script graph into a `Source`. |
| `nightmonkey/` | The `nightmonkey` binary: snapshot in, AOT-compiled module out. The optional `wizen` Cargo feature also accepts programs and drives wizer as a library. |
| `wasm-jit-runner/` | Wasmtime-based runner for the in-process flow: the `night_compile` hostcall runs the compiler over the shell's live heap and injects the bodies. |
| `configs/` | Benchmark-lane mozconfigs for the SpiderMonkey tree (`mozconfig-native`/`-ion`/`-wasm`/`-weval`); the NightMonkey build itself uses `spidermonkey/mozconfig`. |
| `docs/` | `DESIGN.md`, `MIR.md` and `MIR-MEMORY.md` (the optimizing tier), `BASELINE.md` (the baseline tier), `PROFILE.md` (compiling with a profile), `INTEGRATION.md` (the SpiderMonkey hook surface), `NEGATIVE-RESULTS.md` (experiments that didn't pay off), `TODO`. |
| `tools/` | Profiling and benchmarking helpers (`opprof.py`, `hotloop.py`, `pairab.sh`, ...), and `corpus/`, which runs SpiderMonkey's tests in the snapshot flow. |

## Building

NightMonkey lives in its own repository and links against a SpiderMonkey
build. SpiderMonkey needs a small patch: `--enable-external-compiler-hooks`,
which adds the per-object/per-script words and the hook table the tier plugs
into, exports the engine's private headers, and builds the shell as a static
library (`docs/INTEGRATION.md`).

Step 1 -- build SpiderMonkey (wasm32-wasi, wizer-capable shell, hooks on):

```
scripts/build-spidermonkey.sh /path/to/firefox
# -> /path/to/firefox/obj-nightmonkey-sm/dist
```

This is `MOZCONFIG=spidermonkey/mozconfig ./mach build` in the SpiderMonkey
checkout. `dist/include-private/` mirrors `js/src` (source and generated
headers) and records the compile flags libjs was built with in
`js-build-config.json`; `dist/lib/` holds `libjsshell.a`, `libjs_static.a`,
`libjsrust.a` and `libpure_virtual.a`.

Step 2 -- build NightMonkey against it:

```
cmake -S . -B build -DSPIDERMONKEY_DIST=/path/to/firefox/obj-nightmonkey-sm/dist
cmake --build build
# -> build/bin/js               (the NightMonkey wasm32-wasi shell)
# -> build/bin/js-inproc        (the same, with the --night-inprocess driver)
# -> build/bin/nightmonkey      (the host AOT compiler)
# -> build/bin/wasm-jit-runner  (the in-process test host, with the compiler)
# -> build/bin/inproc-shell.sh  (the harness wrapper)
```

The CMake build compiles the runtime and the shell with exactly the flags
libjs used (same sysroot, target, ABI flags and force-included configuration
headers), and drives Cargo for the host tools. Options:
`-DNIGHT_INPROCESS=OFF` drops the in-process lane (no `js-inproc`, no
runner); `-DNIGHT_DEBUG=ON` turns on the runtime diagnostics and
the crash-on-failure of the in-process lane; `-DNIGHT_DEBUG_ENV=ON` makes
activation read `NIGHT_GC_STATS` and `NIGHT_CENSUS_TRACE` from the
environment; `-DNIGHT_CHECK_TYPES=ON` checks field types at run time
(see "Checking field types" below); `-DNIGHT_ENGINE_VERSION`
selects the engine version (below).

Plain `cargo build` works for the Rust crates.

### Engine versions

The compiler's opcode table (`JSOp`, opcode lengths and stack effects)
is generated from the engine's `vm/Opcodes.h` by
`scripts/gen_opcodes.py` and checked in under `compiler/src/opcodes/`,
one file per supported engine version, each recording a digest of the
header it came from. A cargo feature named after the version selects the
table a build targets, and the lowerings feature-guard any per-version
differences. The default is `ff153`. The Rust crates also build with `ff147`,
but the runtime only builds against Firefox 153. The CMake build checks that
the selected table is what the engine being built against generates:

```
scripts/gen_opcodes.py check ff153 /path/to/firefox/obj-nightmonkey-sm/dist/include-private/vm/Opcodes.h
```

so an engine whose bytecode differs from the table, in shape or in
meaning, forces a build failure. To support a new engine: review its
`Opcodes.h` diff against the lowerings, then (e.g. for version
`ff153`)

```
scripts/gen_opcodes.py generate ff153 /path/to/that/Opcodes.h
```

declare the `ff153` feature in `compiler/Cargo.toml` and the crates
that forward it (`snapshot`, `nightmonkey`, `wasm-jit-runner`), add its arm to
`compiler/src/opcodes/mod.rs`, and condition the lowering changes on
`feature = "ff153"`.

The irregexp bytecode has its own format. `runtime/NightRegExpBytecodes.h`
lists the opcodes and operands for `ff153`, and the runtime fails to compile if
they differ from the engine's. A new version also needs a decoder in
`compiler/src/wasm/regex/`. Review the diff of the engine's
`irregexp/imported/regexp-interpreter.cc` too, because the checks don't cover
what a bytecode does.

CI (`.github/workflows/ci.yml`) builds both trees and runs the Rust unit
tests, NightMonkey's regression tests, and the jit-test suite in the MIR
and baseline lanes. It does not run the jstests, which take hours.

## Prerequisites

- A SpiderMonkey checkout on the tracked branch, bootstrapped for the JS
  shell (`./mach --no-interactive bootstrap --application-choice=js`) plus
  the wasm32-wasi sysroot in `~/.mozbuild` (see `.github/workflows/ci.yml`
  for the exact steps).
- A Rust toolchain with the `wasm32-wasip1` target
  (`rustup target add wasm32-wasip1`), CMake 3.20+.
- `wasmtime` on `$PATH` or at `$HOME/bin/wasmtime`, to run compiled modules.

Wizer is a library dependency of `nightmonkey`; there is nothing to install.

## Flow 1: snapshot (the shipping flow)

To compile a program:

```
build/bin/nightmonkey --shell build/bin/js program.js -o program-aot.wasm
wasmtime run program-aot.wasm
```

`nightmonkey` snapshots the shell with Wizer in-process, then rewrites
the snapshot and appends compiled bodies. The program's top level runs
*during* wizening, so setup and class construction are captured in the
image, and the resumed snapshot calls the program's global `main()`.

Passing a pre-made snapshot instead of a `.js` file also works, and is the
fast inner loop for compiler work:

```
nightmonkey --shell build/bin/js program.js --keep-snapshot snap.wasm -o out.wasm
nightmonkey snap.wasm -o out.wasm      # recompile without re-wizening
```

The module contains the program's source text in compressed form, for
`Function.prototype.toString`. `--source plain` keeps it uncompressed, and
`--source none` leaves it out, so that functions print like native ones. If you
run Wizer on the shell yourself, pass `--init-func night.initialize.plain` or
`--init-func night.initialize.none` instead.

`nightmonkey --help` lists the diagnostics (`--stats`, `--dump-tiers`,
`--dump-mir`, `--dump-facts`, `--dump-graph`, ...), the instrumentation
switches (`--mir-exit-census`, `--block-census`) and the compilation
options (`--keep-names`, `--pipeline`, `--strict-coverage`).
Debug sections are stripped by default; `--keep-names` retains them.

To see what a program compiles to, `tools/viz.py` writes one HTML page with,
per script, its source, its bytecode, its MIR and the lowered waffle IR side
by side, linked: click a line, op, instruction or value and its counterparts
in the other columns light up (the URL keeps the selection, so links can be
shared):

```
tools/viz.py program.js -o program.html                  # runs nightmonkey --viz
tools/viz.py react.js -o r.html --only '^pushAttribute$' # a big program: pick scripts
```

## Flow 2: in-process (drop-in shell for jit-tests)

Run a program:

```
build/bin/wasm-jit-runner --dir / --cache-dir ~/.cache/wjr \
    build/bin/js-inproc -- --night-inprocess /abs/path/program.js
```

The script path must be **absolute**: the guest resolves paths against the
runner's preopen root (`--dir /`). `--cache-dir` caches the compiled shell.
Everything after `--` goes to the JS shell. Omitting `--night-inprocess` runs
the same binary as a plain interpreter -- the interpreter-only ("interp")
lane, the differential reference for the compiled lanes.

The compiler runs in the runner, not in the shell: a compiler change
reaches the lanes through `make -C build wasm_jit_runner`, a runtime or
engine change through `make -C build js-inproc` (or `make -C build` for
both). The runner compiles with Rayon; `WJR_COMPILE_THREADS` caps its
threads, and `WJR_COMPILE_STATS=1` prints the walk and compile times.

The jit-test suite in the default (MIR) lane and the interp lane, from
the SpiderMonkey checkout's harness:

```
scripts/run-jit-tests.sh /path/to/firefox build -- -j16
NIGHT_INPROCESS_OFF=1 scripts/run-jit-tests.sh /path/to/firefox build -- -j16
```

Compiler flags for the in-process batch (the same ones `nightmonkey`
takes) go in `NIGHT_OPTIONS`, which the wrapper passes to the shell as
`--night-options`. For example, the baseline-tier lane, failing any test
whose script ends up interpreted:

```
NIGHT_OPTIONS="--pipeline baseline --strict-coverage" \
    scripts/run-jit-tests.sh /path/to/firefox build -- -j16
```

`--dump-tiers` reports, per script, which tier compiled it and why others
declined (`docs/BASELINE.md`).

`scripts/run-jstests.sh` does the same for jstests (hours for the full
suite; append a path to scope). Every lane is expected to pass completely.
Every lane skips `tests/wasi-jit-test-excludes.txt` and
`tests/wasi-jstests-excludes.txt`: tests the wasm32-wasi shell cannot run at
all (no Intl, no shared memory or Atomics, no threads, no time zone database,
a small native stack), independent of the tier. The compiled lanes additionally
skips `tests/jit-test-excludes.txt` and `tests/jstests-excludes.txt` (passed
as `--exclude-from` / `--exclude-file`, so the same tests still run in the
interp lane): tests exercising designed-out capability -- the debugger /
frame-introspection / interrupt classes -- plus an annotated artifact class
(GC-introspection tests sensitive to the tier's literal-string and
allocation profile; each carries a comment). The SpiderMonkey tree carries
no test annotations for NightMonkey. NightMonkey's own regression tests
(`tests/jit-test/`) run in the compiled and interp lanes with
`scripts/run-night-tests.sh`. The tests for the snapshot flow
(`tests/snapshot/`) run with `scripts/run-snapshot-tests.sh`.

## Checking field types

Compiled code reads the fields of an object without a check if the object's
class word claims their types (`docs/MIR.md` §4.6). In a build with
`-DNIGHT_CHECK_TYPES=ON`, each guard of a class word compares the object's
fields with the claims, and each major garbage collection does so for all
objects. A wrong field aborts the program with a line that starts with
`NIGHT_CHECK_TYPES:`, also if no compiled code would have read it. The checked
code is slower, but its results are the same.

Use such a build like any other, with `scripts/run-snapshot-tests.sh <build>`,
`scripts/run-night-tests.sh <build>` or `--build <build>` of
`tools/corpus/corpus.py` (below). A random program should call `gc()` at its
end, so that objects that it changed but didn't read again are checked too.

## Running SpiderMonkey's tests in the snapshot flow

The harness scripts above run each test in the in-process flow, where a
test's top level is only compiled by the baseline tier. `tools/corpus/corpus.py`
runs jit-tests and jstests (test262 and non262) in the snapshot flow instead.
It moves the code of each test into functions that the MIR tier compiles,
runs a part of it before the snapshot and the rest after it, and compares
everything the test computes or checks with a native SpiderMonkey shell. That
shell must have the same engine version. `wasmtime` must be in the `PATH`.

```
T=/path/to/firefox/js/src
tools/corpus/corpus.py prepare /tmp/t262 --native /path/to/js --sample 2000 $T/tests/test262
tools/corpus/corpus.py run /tmp/t262 --native /path/to/js --build build mir base s3
tools/corpus/corpus.py one /tmp/t262 --native /path/to/js --build build mir 629
```

`prepare` takes files and directories. It converts the tests, which are then
called units, and leaves out those that can't be converted, that fail in the
native shell or that are in the exclusion lists. `run` compiles up to 20 units
as one program in the lanes `mir`, `base` (baseline tier) and `s<n>`
(`--mir-stress <n>`). An interrupted run continues where it stopped. `one` runs
a single unit and keeps the program, the compiler's log and all outputs.

With `-j 4` on a busy 32-core machine, one lane took 15 minutes for all
jit-tests (4,100 units), 3 minutes for non262 (1,200 units) and 18 minutes for
the `language/expressions` and `language/statements` folders of test262 (15,600
units). `prepare` takes one to three minutes per suite. On Linux, each program
may use 8 GB of memory.

`run` exits with 1 if a unit has a kind other than `interpreter` or `native`.
Each line of `<workdir>/result.<lane>` is a unit with a difference: its kind,
number and test, and the first difference (native <> compiled).

| Kind | Meaning |
|---|---|
| `wrong`, `trap`, `timeout` | The unit differs from the native shell and from the interpreter, also when it is run alone. |
| `compile` | `nightmonkey --strict-coverage` failed. |
| `batch-only` | The unit only differs together with others. The line lists the batch, whose units can be passed to `one`. |
| `interpreter` | The interpreter gives the same result as the compiled code, so the compiler isn't the cause. |
| `native` | The native shell fails if the unit is run alone. |

Known false alarms:

- A test that recurses until the stack is full reaches a different depth in
  every lane, and is reported as `wrong` or `trap`. Some test262 tests of
  `Promise.race` and similar functions do this once they are repeated.
- The Wasm shell has no ICU. Tests with Unicode property escapes or `Intl` are
  left out, but others can still depend on Unicode tables.
- Tests that count garbage collections or print how much memory was freed are
  reported as `wrong`.
- A few jit-tests are over the compiler's size limits or the memory limit and
  are reported as `compile`.

What the shell prints at build time, such as an uncaught error, isn't compared.
It is in the compiler's log.

## Build-system notes

- The shells link no NightMonkey Rust code: the compiler is a host tool
  (`nightmonkey`, `wasm-jit-runner`), and the in-process driver in
  `js-inproc` is a C++ stub around the `night_compile` hostcall.
- Layout facts the compiler bakes into generated code are pinned by
  `static_assert`s in `runtime/NightInlineHeap.cpp` against the engine
  headers, and the snapshot reader checks the registration block's ABI
  version and layout descriptor at runtime, so a SpiderMonkey upgrade that
  moves a field fails to build or refuses to compile rather than
  miscompiling. The opcode table is checked in per engine version and
  verified against the engine's `Opcodes.h` by every build (see "Engine
  versions").

For performance work, the benchmark-lane configs
(`mozconfig-native`/`-ion`/`-wasm`/`-weval`) live in `configs/`.

## Documentation

- **[`docs/DESIGN.md`](docs/DESIGN.md)**: the design of record: the
  soundness model and the object stamp, the MIR and baseline tiers, the
  analysis (data structures,
  lattices, abstract interpretation), the runtime ABI, and the known
  limitations and rough edges.
- **[`docs/MIR.md`](docs/MIR.md)** and **[`docs/BASELINE.md`](docs/BASELINE.md)**:
  the two compiled tiers: MIR's IR, types, exits and onramps, and the
  baseline tier MIR exits to.
- **[`docs/PROFILE.md`](docs/PROFILE.md)**: profiles of which code runs, for
  smaller modules.
- **[`docs/INTEGRATION.md`](docs/INTEGRATION.md)**: the SpiderMonkey side:
  the `--enable-external-compiler-hooks` surface NightMonkey plugs into,
  organized by mechanism, and how to port it to another SpiderMonkey.
- **[`docs/NEGATIVE-RESULTS.md`](docs/NEGATIVE-RESULTS.md)**: experiments that
  didn't pay off, and why. Read it before starting an optimization.
- **[`docs/TODO`](docs/TODO)**.
