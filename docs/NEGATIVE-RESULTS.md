# Negative results

Experiments that didn't pay off, with the reason. Check this list before you
start an optimization. Another attempt can still make sense if something has
changed. If we know what that could be, the entry mentions it.

Unless noted otherwise, the experiments ran in December 2026 on the Firefox 153
engine and Wasmtime 51 with Cranelift on x86-64, with Octane, JetStream 3 and
server programs such as react-ssr and zod. Speed is counted in executed
instructions. Sizes are of the generated code without the engine.

When you add an entry, state the idea, the numbers, the cause and the condition
for another attempt, in a few lines.

## Tiers and policy

**Avoiding baseline bodies by handling failed reads in MIR.** If a property read
misses its cache, it goes on in MIR and doesn't exit. Modules grew by 1.3 to
7.7%, and only 27 to 68 more baseline bodies per program became unnecessary.
Most functions have other exits, so its baseline body is still needed.

**Baseline bodies with fewer inline fast paths.** The Wasm got 2 to 4% smaller
for about 10% more instructions, and ML needed 2.6 times as many in the
strictest form. Some hot loops run in baseline, for example in methods that a
constructor calls on `this`.
`--cold-functions compact` does this for functions that never ran by a profile.

**Exiting on every layout miss.** box2d needed 16% fewer instructions, raytrace
20% more. If only reads of objects known to the analysis exit, splay still takes
17% more cycles.

**Leaving large functions in baseline by a simple size limit.** React became 2.5
times slower because of functions that ran only 2.6% of its instructions. This is
why `--mir-cutoff` has a higher limit for scripts with loops and scripts called
from loops.

**Treating recursive functions as hot.** Over nine programs, 0.2% fewer
instructions for 1.3% more machine code. Keeping their allocations, stores and
calls inline as well brought the same 0.2% for 4.7% more. react-ssr gained the
most, with 1.1%. A profile finds the functions that matter.

**A larger share of hot functions in a profile.** Counting the functions with 99%
of the executed instructions as hot, and not those with 95%, saved 0.2% of the
instructions for 1.8% more code.

**Treating functions with unknown indirect callers like hot ones.** The code grew by
2.5 to 3.2% for at most 1.1% fewer instructions. mandreel, the program with the
problem, gained as much from the higher size limit alone, which they have now.

**Not compiling functions that can't run anymore.** After the top level has run,
at most 2% of the bytecode belongs to functions that nothing in the heap can
reach. Bundlers keep each module's wrapper function in a table.

## MIR

**Higher inlining limits.** With `MAX_INLINE_SITES` at 16 and
`CONSTRUCT_CLOSURE_CAP` at 1,200, instead of 8 and 300, raytrace needed 14% fewer
instructions but 4 to 8% more cycles. Measure cycles on an idle machine before you
raise a limit.

**Scalar replacement of small objects that escape somewhere.** In raytrace, only
about 1 in 100 allocation sites doesn't escape, even with higher inlining limits.
Creating the object once all of its fields are known (`mir/sink_new.rs`) helped
more.

**Reading the stamp epoch only where the paths after a call differ.** React gained
at most 1%, navier-stokes lost 5%. Cranelift then spills the base of the linear
memory in hot loops.

**A cheaper inline `instanceof`.** It saved 3.5 of about 59 instructions per
iteration in a loop that does little else, and nothing measurable in programs.

**`switch (typeof x)` as type tests.** graphql needed 0.1% more instructions, and
zod, rxjs and immer didn't change. The `typeof` operations that remain at run
time are 0.8% of graphql's instructions.

**Unboxing with a branch per type.** 1% fewer instructions and no change in cycles.

**Keeping a live value in the same frame slot across calls.** 0.1% less machine
code. The rules about which slots are valid when a GC runs are easy to break, so a
small gain isn't worth a change there.

**Operations on raw numbers in inlined callees.** Primitive operations on operands
known to be numbers, in functions that are inlined, were compiled without boxing.
Octane's mandreel executed 2% fewer Wasm values, and no other program changed,
because few inlined functions compute with their arguments. This could change if
more numeric functions are inlined.

**No layout guard on `this` at function entry.** Each field access then checks for
itself. espree needed 42% fewer instructions and rxjs 10% fewer, but richards 26%
more, OfflineAssembler 14%, deltablue 12% and typescript 10%. Giving more objects a
layout gets espree's gain without the losses. A choice per class could still help
rxjs.

**No type claim for a field if any function writes a value of unknown type to it.**
deltablue needed 2% more instructions and bigdenary 1% more. Now only the writes of
the constructor count.

**The layout of the nearest known parent for objects of unknown subclasses.** No
program changed. They get the layout of the constructor that creates them.

## Types from outside

**Types from TypeScript annotations.** Hints made from the declared types were
correct, but added almost nothing in six programs to what the analysis finds by
itself. In the first version some programs became slower, because the hints
predicted layouts for objects that never got one. This could change for programs
in which the analysis fails and the declared types are precise.

**Types and layouts recorded in a run.** At most about 2% fewer instructions, in zod
and hono.

**Choosing the inline tests of conditions by hints or a profile.** 0.1 to 0.4% less
code and no change in speed. Without any inline test in the conditions of MIR
bodies, the code would shrink by only 0.8%.

## Code size

**Outlining sequences that recur across functions.** Estimated on typescript for
MIR bodies: 6.5% less Wasm but only 2.5% less after gzip, with 430,000 to 570,000
added calls. Outside of loops, it is 1.4% after gzip. Only for cold blocks, it is
0.1%. gzip already removes most of this repetition.

**Merging equal tails of blocks.** 0.04 to 0.35% of the bytes of compiled scripts,
or at most 0.39% if equal parts of tails count too.

**Several shared exits per function, one per frame shape.** The machine code got
1.0% smaller and the code after gzip 0.9% larger. crypto gained 1.4%, but the
average speed didn't change. One shared exit per function is simpler.

**A shared function for whole property reads.** In baseline bodies, it cost 5.4%
more instructions on average with `--pipeline baseline`, and 12.5% in box2d. In all
code outside of loops, the Wasm got 4.2% smaller for 4.1% more instructions. With
only the miss path shared, the size didn't change. Baseline bodies might still
profit in the default pipeline, where they run rarely: 1.2 to 3.1% less machine
code for 0.6% more instructions, but this needs a cheaper path for misses.

**Defining all properties of a literal in a shared function.** 0.2% less machine
code for 0.5% more instructions, and 7.1% more in react-ssr.

**Local variables at fixed positions by type.** About 5% less after gzip, because
equal code gets equal bytes. Winch reserves stack space for each declared local,
so a simple recursive call grew from 192 to 609 bytes of stack, and richards and
acorn needed 3 to 4% more instructions. The numbering used now gets most of the
gain without additional locals.

**Wasm exceptions for errors.** Testing the results of calls and returning errors
takes 1.4 to 1.8% of the Wasm and about 6.5% of the machine code, which is an upper
bound for the gain. Exceptions need tables and landing code too. waffle doesn't
support them, nor does Winch in Wasmtime 51, and throwing would probably become
slower. This is worth another look once both support them.

**Small encoding changes.** None of these is worth its code:

- Removing dead stores to frame slots: 0.0 to 0.2% of the bytes.
- Removing unused loads from constant addresses: 0.08% less Wasm, and 0.3% more
  instructions.
- Writing address constants relative to a base: 0.2% less after gzip in typescript,
  1% more in react-ssr.
- A fixed operand order for commutative operations: no change after gzip.
- More uniform function indices: at most 0.4% after gzip.

## Regular expressions

**Testing the first characters in the loop that skips to a possible match.**
regex-dna needed the same number of instructions, because its loop advances by 8
characters without testing any. This needs a program whose loop finds many
candidates.

**A higher size limit for regexps found in the heap.** With 1 MB instead of 512 KB,
marked needed 4% fewer instructions, but its Wasm grew by 90%. This needs more
compact code for regexps first.

## Snapshots and backends

**Shrinking the initial memory to get smaller `.cwasm` files.** If the initialized
range drops below 16 MiB, Wasmtime stores it as one image with all of its zero
pages. react-ssr's `.cwasm` grew by 12 MB when that happened. This could change if
Wasmtime stored only the pages that aren't zero.

**Saving locals to memory around calls that rarely run.** A patched waffle did this
in loops, so that Cranelift doesn't spill on the fast path. navier-stokes needed 15%
fewer instructions, and all other programs were between 1.4% fewer and 1.3% more.
Branch hints for cold blocks are simpler and help more programs, but need a waffle
release that can write them and Wasmtime 52 with `-W branch-hinting`.
