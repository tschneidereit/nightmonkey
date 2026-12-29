# Profiles

A profile tells the compiler which code of a program ran in earlier runs. Code that never
ran is compiled to less Wasm. A profile only changes how a program is compiled, never what
it does: with a wrong, stale or empty profile, the program is only slower or larger.

## 1. Use

    nightmonkey --profile-generate --shell js app.js -o gen.wasm
    wasmtime run --dir . --env NIGHT_PROFILE=app.prof gen.wasm
    nightmonkey --profile-use app.prof --shell js app.js -o app.wasm

- **`--profile-generate`** makes a program that counts how often each basic block runs. It
  only has baseline bodies.
- **When it exits**, the program appends its profile to the file that the environment
  variable `NIGHT_PROFILE` names. Without that variable it writes the profile to stderr.
- **A program that doesn't exit**, such as a server, has the exported function
  `night_profile_write`, which does the same at any time. Each call writes the counts since
  the last one, so all calls together write each count once.
- **`--profile-use <file>`** can be given several times. All profiles add up, as do all
  sections of one file. To profile several workloads, run the program several times with
  the same file.
- **`--stats`** prints how many scripts ran, never ran and aren't in the profile.

What the profile changes:

| Option | Effect |
|---|---|
| `--cold-functions baseline` (default) | A function that never ran gets no MIR body, only a baseline body. |
| `--cold-functions compact` | Its baseline body has no inline fast paths either. Neither do blocks that never ran in the baseline bodies of other functions. |
| `--cold-functions interpreted` | It isn't compiled, so the interpreter runs it. |
| `--cold-blocks compiled` (default) | In a MIR body, blocks that never ran are compiled like the others. |
| `--cold-blocks exit` | They exit to the baseline body. |

A function that never ran isn't inlined either, and doesn't count towards the size cutoff
(MIR.md §11). A function that isn't in the profile is compiled as without a profile.

The functions that ran most, as many as it takes for 95% of all counts in the profile, are
compiled for speed: the size cutoff doesn't apply to them, and their calls and property
stores outside of loops are compiled like those in loops.

The options that aren't the default save more, and cost more if the program runs code that
the profile doesn't have. The profiled workload should therefore reach everything that has to be fast.

## 2. Format

A profile is a text file:

    night-profile 1
    f 9f3c61d20b7a4e15 parseExpression 120:3
    blocks 0:5210 17:5198 44:12
    f 01b2c3d4e5f60718 rarelyUsed 480:1
    blocks
    end

- A section starts with `night-profile 1` and ends with `end`. Text outside of sections is
  ignored, so a section can be part of a log.
- `f <key> <name> <line>:<column>` starts a function. The name and the position are only
  for readers.
- `blocks <pc>:<count> ...` has the basic blocks of the function that ran, each by the
  offset of its first instruction in the function's bytecode. Block 0 is the entry.
  `blocks` without counts means that the function never ran.
- Lines of other kinds are skipped, so that other kinds of records can be added.
- A section without `end` or a count that can't be read is an error.

The key is a hash of the function's own code: the bytecode, the strings it refers to, the
number of parameters and a few flags (`FunctionKey::of`). A change elsewhere in the program
doesn't change it. A changed function gets a new key, and the profile doesn't have it.
Functions with the same code have the same key, and their counts add up. Hashes depend on
the engine's bytecode, so a profile is only useful for the engine version that made it.

## 3. Implementation

- `compiler/src/profile.rs` reads profiles, and finds the scripts of the program in them
  (`Known`).
- With `--profile-generate`, a baseline body adds 1 to a 64-bit counter in linear memory at
  the start of each basic block (`Gen::count_block`). A table (`profile::Table`) has the `f`
  line of each function, and the pc and the counter of each of its blocks. The memory
  regions are `profilePtr` and `countersPtr` in `NightEnv.h`.
- `night_profile_write` in `NightRuntime.cpp` writes the section and clears the counters.
- `--profile-random <n>` makes up a profile by which a third of the functions and of the
  other functions' blocks never ran. Tests and fuzzing use it to mix the tiers.
