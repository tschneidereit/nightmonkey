# NightMonkey MIR

MIR is NightMonkey's optimizing tier and the default pipeline
(`--pipeline mir`; `--pipeline baseline` is the alternative). The IR,
validator, printer/parser and optimizer are in `compiler/src/mir/`. The
builder (JSOps to MIR), inliner and lowering (MIR to waffle) are in
`compiler/src/wasm/mir/`.

Two companion documents:
- `docs/BASELINE.md`: the baseline tier, its frame format, and its side
  of exits and onramps.
- `docs/MIR-MEMORY.md`: memory optimization (LICM of reads, forwarding,
  scalar replacement, partial escape, loop-carried caching) and the data
  ops it rests on.

"Likelier" is the static analysis whose predictions (`LikelyFacts`)
MIR is built from. A prediction is never a proof: what MIR relies on is
established by a guard, or by a claim the runtime maintains.

## 0. Summary

- **MIR holds only optimized code.** The baseline tier is the deopt
  destination and the source of onramps back into MIR. Baseline keeps
  the whole JS frame in NightStack memory, and that frame format is the
  whole interface between the tiers. MIR and baseline are separate Wasm
  functions.
- **The IR is SSA over a CFG with typed blockparams.** Locals, args,
  `this` and the JS operand stack are SSA values. MIR code touches the
  NightStack only to root GC things, to lay out calls, and for the few
  slots kept current in the frame (§5.1).
- **Invariants are structural.**
  - Per-object facts live in the type of the object reference.
  - Global facts (fuses and the like) are *ghost values*: checking ops
    produce them, and the ops that rely on them consume them.
  - *Fences* say which types may not be live across them. *Weakening*
    is how code complies.
  - A validator checks all of this. There is no implicit flow typing.
  - Every kill is either predicted by the analysis or dynamic (a dirty
    edge), and the validator checks that too (§4.5).
  - The builder guards killable facts locally at each use. Guard folding
    and hoisting (§10) merge the guards afterwards.
- **A type is (representation × refinement).** "NaN-boxed, known int32"
  and "raw i32" are different types. Unboxing the former is infallible;
  unboxing an arbitrary Value is a fallible guard.
- **A fallible op is a terminator.** Its failure edge usually exits to
  baseline, but may run a slow path and merge back.
- **An exit carries the whole frame state.** An onramp reads the frame
  as `Val(⊤)` values and guards its way back to typed code.
- **MIR is the sole input to the backend.** Everything a lowering needs
  is in the op, its attachment, or a module table.
- **Accesses carry alias regions**, which supports classical load/store
  optimization without a functional memory model.
- **Lowering handles GC rooting.** It does not appear in MIR.
- **MIR has no reducibility invariant.** An onramp into a nested loop
  side-enters the loops around it. MIR declares its loops, and the
  lowering gives each loop a single entry (§5.4).

## 1. IR structure

MIR is a separate IR from waffle's Wasm-level ops; it is lowered *into*
waffle.

- **Module tables** (`mir/module.rs`), referenced by id: atoms, layouts,
  snapshot objects, fuses, global bindings, natives, alias regions. A
  layout lists its fields in slot order, each with its claim. A slot the
  module does not describe is a `hole`, and a typed field with no slot
  prediction is listed by name only (`named`).
- **A `Func`** (`mir/func.rs`) holds blocks, values and instructions in
  entity arenas, plus roots, declared loops, the frame shape, and the
  frames of inlined callees. `inst_frame` says which frame each
  instruction runs in.
- **Blocks** have typed params, and a block's last instruction is its
  only terminator. A terminator's outputs are not instruction results: a
  successor edge passes each, per target param, as `EdgeArg::Out`. So an
  output exists only where the op succeeded, and weakening on an edge is
  a param of a weaker type.
- **Attachments** hold what the lowering needs that is neither an
  operand nor derivable from operand types: IC and call cells, a store's
  per-class field types, candidate call targets, the originating `Site`.
  Nothing after the builder reads `LikelyFacts`.
- **The text format** (`mir/print.rs`, `mir/parse.rs`) is used for pass
  and validator tests (`compiler/src/mir/tests/`). `--dump-mir` prints each
  built body.
- **The validator** (`mir/verify.rs`) runs after optimization. A script
  whose MIR fails it is compiled by baseline alone, with the reason
  `BUG: invalid MIR` in `--dump-tiers`. Such a decline fails no test:
  `.claude/skills/nm-bench/declines.sh` counts them. It checks:
  1. structure: one terminator per block, edge arity, roots, and every
     natural loop declared;
  2. dominance, over every root at once (a virtual super-root);
  3. subtyping on edges;
  4. operand types, and that a declared result type is a supertype of
     the op's rule;
  5. fences (§4.1), and that no value keeps a claim on a class word that
     `init_field`, a stamp or a `restamp` changed;
  6. that every static kill is predicted (§4.5);
  7. that no raw pointer crosses a may-GC op (§4.4);
  8. the boundary: exits and onramp roots carry exactly the script's
     frame, each loop has one preheader (§5), and an `exit.inline` passes no raw
     value made in its own block.

## 2. Type lattice

### 2.1 Types

```
Type := Val(VSet)          boxed JS::Value, wasm i64
      | I32(IRange)        raw i32: JS number, int32-valued, never -0
      | Int(IRange)        raw i64: JS number, integral, |x| <= 2^53, never -0
      | F64(NumInfo)       raw f64: any JS number
      | Bool               raw i32 0/1
      | Obj(ObjInfo)       managed ref to JSObject
      | Str(StrInfo)       managed ref to JSString
      | Raw(RawKind)       interior pointer; not live across a may-GC op
      | W32 | W64          machine words; not JS values
      | Fact(FactKind)     ghost value: no runtime representation (§3)
```

```
VSet        := { tags: TagSet, num: NumInfo, obj: ObjInfo, str: StrInfo }
TagSet      ⊆ { undefined, null, boolean, int32, double, string,
                symbol, bigint, object, magic }
ObjInfo     := { kind: ObjKind, singleton: Option<SnapObj>,
                 layout: Option<LayoutClaim> }
ObjKind     := Any > Native > { Plain, Array, Function(Option<ScriptId>),
                                TypedArray(TaKind), Arguments, Env }
LayoutClaim := { keys: [lo,hi], types, slots, closed: bool,
                 state: Published | Prefix(S) | Constructing(S) }
```

- **`int32` and `double` in `TagSet` are tags.** An integral double can
  be double-tagged. "Is a number" is `{int32, double}`.
- **`magic`** covers the engine's magic values (the TDZ sentinel,
  element holes). They are not JS-visible, but a frame slot can hold
  one, so `Val(⊤)` includes it. Nothing unboxes a magic value;
  `guard.tags` can remove it.
- **Element holes are not in element types.** A dense element load
  fails on a hole.
- **Invariant components** hold for the value's lifetime: tags, numeric
  info, `kind` (a JSClass never changes), `singleton`, a function's
  script, atom identity. **Killable components** are heap-dependent:
  `layout` and `Fact` values. Fences kill only these.

### 2.2 Subtyping and conversions

- **Subtyping** is within one representation only, and pointwise.
  Passing an arg to a blockparam of a supertype weakens it implicitly.
- **Conversions are explicit:** `box` (and `box.double`, which keeps the
  double tag), infallible `unbox.*` where the type proves the tag,
  widening (`i32.to_int`, `i32.to_f64`, `int.to_f64`), and fallible
  `guard.unbox.*`.
- A declared result type may be any supertype of the op's rule.
  `weaken` is the op whose only purpose is that.

### 2.3 Constructors

An object under construction carries the CONSTRUCTING sentinel in its
class word instead of an identity (§4.3), with the *early key* of the
layout being built. Its type is `Obj{K constructing(S)}`, where `S`
(`FieldSet`) is the set of K's fields added so far, in whatever order.
`prefix(S)` claims at least those fields.

- `Constructing(S) ≤ Prefix(T)` and `Published ≤ Prefix(T)` where the
  former's fields include `T`. Two different states join to the prefix
  of their intersection. A constructing type is **not** a subtype of the
  published one: a stamp guard would fail on it.
- The class word records the set's first 16 positions
  (`FieldSet::WORD_BITS`). A field past them is added only after all
  before it (`FieldSet::may_add`).
- The word's set may under-report (the generic add arm does not update
  it), which is safe: `guard.ctor` then fails and exits. Over-reporting
  would not be safe.

**Ops.**
- `guard.ctor K, S` establishes the state: the sentinel, the early key,
  SLOTS (and TYPES), the set `S`, and a slot span of exactly `S`'s. Every
  field is at its row's slot, so any other property would raise the
  span. The state is therefore exact.
- `init_field` adds a field not yet there, of a value guarded to the
  field's claim. It replays the site's add-transition row inline. An
  add ahead of other fields first stores undefined in the skipped slots,
  since the GC traces the span. The slow path
  (`night_runtime_init_field`) does a plain add that runs no JS, and the
  op fails (exits) unless the object ends in exactly the next state.
- A field already added is a typed `load_field`/`store_field`.
- `publish_layout`, once every field is there, stamps K. The claim is
  exact, so it also sets CLOSED where the layout allows (§4.3). It kills
  constructing claims, with a witness.
- `ctor.stamp` at a constructor's return does the same dynamically, for
  a `this` the builder did not track: a no-op unless `this` is still
  under construction for that layout and complete. `ctor.publish` does
  it before a call made during construction (`ctor_publish`), so that a
  method called on `this` finds a published object.

**Where a constructing `this` comes from.**
- *Inlined `new`.* `new_this` allocates from the constructor's
  `prototype`, running no code (`create_this` where that is not
  possible). `guard.ctor K, 0` restates what the allocation wrote; its
  failure is unreachable. The callee is built for that `this`
  (`callee_ctx`), with no entry guard.
- *With leading fields.* Where the constructor's bytecode starts with
  `this.f = <formal>` stores of its row's first fields
  (`ctor_formal_prefix`), `new_this.init` makes the object with those
  fields from the construct's arguments, and the body skips the stores
  (`prefill_pcs`). Nothing between those stores can observe `this`. The
  construct cell holds the final shape and the shapes of the prototype
  chain (at most two objects), which prove that the adds are plain. A
  miss goes to `night_runtime_new_this_init`; a non-plain add fails the
  op before the `new`.
- *Standalone.* A constructor compiled on its own guards its `this` to
  `constructing(0)` at its first add, which exits for a call without
  `new`.
- *Unknown class.* If the class of `new.target` isn't known at compile time,
  the runtime gives the object that class's layout. If the class has none,
  as for a class that extends an argument, the object gets the layout of the
  constructor that creates it (`CtorAlloc`). The construct cell keeps the
  resulting class word.
- *Methods and wrappers.* A method called on a constructing `this`
  (directly, or by `.call`/`.apply`) is spliced built for that state. The
  caller keeps a boxed copy, hinted with the state the callee leaves
  `this` in (`this_out`, `ctor_hint`), and guards that state back at its
  next use. A wrapper constructor's forward exits where the target is
  not the resolved one (`CTOR_FWD_EXITS`).
- *Field initializers.* The constructor's call of an initializer is
  inlined in the same way. The initializer defines the field
  (`InitProp`), which is an `init_field` as an assignment is. If the
  prototype chain has a setter or a read-only property of the name, an
  assignment differs from the definition. The add isn't plain then, so
  `init_field` fails, and baseline defines the field.

A builder run's only constructing object is its own `this`. A fence
demotes it to a boxed, hinted object; a published-layout hint would be
wrong.

## 3. Global facts (ghost values)

`Fact(kind)` values have no runtime representation. Checking ops produce
them, ops that rely on them take them as operands, and the lowering
drops them. Since they are values, CSE and dominance come for free, and
fences kill them like any other type.

- `Fuse(id)`: from `check.fuse`. A global the runtime has fused (a
  primitive literal) becomes a constant.
- `Binding(id)`: from `check.binding` or `check.binding.write`. The
  binding's slot is resolved against the global's live shape (or its
  value fuse is armed), and for a write it is writable. `load_gname` and
  `store_gname` consume it. An unresolvable binding exits: once a
  syntactic global is resolved, the check holds. A read whose value fuse
  is armed takes the value from the fuse's cell. The module declares
  whether the binding is `lexical`, which means a top-level `let`, `const`
  or `class` initializes it. Its slot is then in the global lexical
  environment, and the check exits if the runtime resolved the name to the
  global object, or the reverse. A lexical binding isn't resolved before
  it is initialized, and a constant isn't writable.
- `BindingFn(id)`, a subtype of `Binding(id)`: from `check.binding.fn`.
  The binding holds a compiled function of the script the analysis
  predicts (`gname_fns`), so `load_gname` through it is that function,
  typed, and a call of it needs no callee guard.
- `NativeIntact(id)`: from `check.native`. A value is the pristine
  native; it backs the typed `Math` calls.

**Predicted functions.** `gname_fns` names a global whose every write
the analysis sees holds one scripted function. There is no code
invalidation, so each read tests a fuse: the binding's value-fuse word
has a state for "holds a compiled function of the predicted script"
(`NightIsCompiledFunctionOf`). A write of anything else leaves that
state. A major GC refreshes armed cells in place (`RefreshBindingCells`),
so a cell tested before a GC still holds the value after it. A call
kills binding facts: whether the callee writes the global is only a
prediction. `store_gname` kills fuse facts, and binding facts where the
binding has a predicted function.

A check's result is not reused for a later check across any op that may
run JS, clean edge or not: a fuse can blow, or the global's shape
change, without moving the stamp epoch.

## 4. Invalidation, weakening, and GC

### 4.1 Fences

- **Each op has a kill pattern** (`KillPattern`), computed from its
  opcode and operand types, over: layout claims as a whole, only their
  TYPES, CLOSED or constructing state, and each kind of fact. A pattern
  may be limited to claims overlapping a key range.
- **The rule:** no value whose type matches the pattern may be live
  across the fence.
- **Where it applies** (`KillSite`):
  - a single-successor op is a fence at the op;
  - a terminator with an `ok_dirty` edge kills on that edge only;
  - another terminator kills on its `ok` edge;
  - a terminator's `err` edge is a fence edge too, except into a *throw
    block*: one with no params, only upcasts and constants, ending in a
    throw exit. Nothing in it relies on a killable component, so it may
    use pre-op values.

### 4.2 Weakening and the clean/dirty rejoin

- Before a fence op, `weaken v : T → T'` makes a new SSA value for use
  after it. On a fence edge, a param of the weaker type does the same.
- A generic op or call that can report its effect is a terminator with
  `ok_clean`, `ok_dirty` and `err` edges:
  - `ok_clean` ends only the claims on objects under construction (below).
  - `ok_dirty` is a fence edge with the op's kill pattern.
  - `err` goes to a throw exit (§5.3).
- **The report is the stamp epoch**, which every demotion of a class
  word bumps. The lowering compares it before and after the helper or
  call. If it didn't move, no claim on a published object was invalidated.
- **Objects under construction** have no such report: an op can add a
  property to one without moving the epoch. If an op runs JS or can add a
  property itself (`setprop.data`, `setelem.data`), it ends every
  `Constructing` claim on `ok_clean` too (`Opcode::kill_on`). The builder
  demotes the object before such an op or an inlined callee, and guards its
  state again (`guard.ctor`) at the next add.
- **The builder's use** (`js_keep`, `dirty_exit`). Where the state at
  the next pc is this op's result on the current frame, `ok_dirty` exits
  there with the result, so the clean path keeps its facts unguarded.
  Where it is not, or there is nothing to keep, the op fences: the
  frame's `Obj` slots weaken to hints (`ObjHint`) and the next typed use
  guards again.
- The IR also supports re-guarding on `ok_dirty` and rejoining
  (`compiler/src/mir/tests/fence_rejoin.mir`).
- **Diamonds.** A typed access whose other arm is a generic op demotes,
  before the split, whatever that arm's fence would demote
  (`demote_for_generic_arm`). A fence on one arm alone would rename slots
  that uses after the join need.

### 4.3 Layout claims, stamp bits, and ICs

Every object has a 32-bit class word (`runtime/NightObjectWord.h`): the
identity (layout key + 1) in the low half, and validity bits above it.

| Component | Meaning | When it fails at a guard |
|---|---|---|
| identity (`keys`) | object has a layout in the range | exit, or the site's IC arm |
| `TYPES` | K's fields hold their claimed types (§4.6) | as identity |
| `SLOTS` | K's fields sit in their row's fixed slots | as identity, if guarded |
| `CLOSED` | no own property outside K's row | the method read's IC arm |

While the sentinel bit is set, the low half is the set of fields added
(§2.3) and bits 18–29 are the early key. `guard.layout` masks the
sentinel in, because a set may equal an identity.

- **`guard.layout keys {types slots closed}`** is one masked compare of
  the word.
- **Where a failure goes.** A method's `this` is guarded once at entry
  and exits. A typed site reads through its IC on a miss, unless the
  receiver was already proven (`ObjHint`), in which case it exits. Under
  TYPES, a value from the IC that doesn't have the field's claimed tags
  exits after the read, so the join has the claimed type.
- **Loads feed the claimed type out.** With `types`, `load_field` yields
  the field's claim; without it, any `Val`, guarded at its definition.
- **Doubles keep their tag in fields that admit them.** `box` turns an
  integral double into an int32, as the engine's `NumberValue` does. That
  test is on the critical path of every number stored. A field whose claim
  admits Double takes the double as it is (`box.double`), since every typed
  read of the field accepts both tags. So do the operands of `prim.*`.
- **Stores expect the claimed type in.** `store_field` with `types`
  requires a conforming value, so it never clears TYPES and is not a
  fence for it.
- **SLOTS is optional in a claim.** If the type proves the slot,
  `load_field` becomes `load_slot` and `store_field` becomes
  `store_slot`: plain accesses with no other edge. Otherwise the op tests
  SLOTS itself and falls back to the IC. The IC arm reports dirty, and
  the access exits at the next pc with its result (`DIRTY_EXITS`).
- **TYPES is shallow.** It constrains what the parent's field holds and
  says nothing about a child object's own claims (§4.6). A child's
  layout is guarded at its first use.
- **Compiled stores never clear identity.** Only structural changes
  (dictionary mode, property change or removal, freeze, swap, object
  flags) do, and those happen in fences.
- **Unpredicted sites** use the data ops (`getprop.data` and others; see
  `docs/MIR-MEMORY.md`) where no known accessor has the name, else
  `js.getprop`/`js.setprop`. Both use inline-cache ladders.
- An unpredicted accessor site probes the accessor cache
  (`accessor.probe`) and calls, or inlines, the accessor.
  A read that goes on in baseline calls the getter from
  `night_runtime_get_prop_ic_miss`, which looks in the same cache first.
- The snapshot reader records the getters that an object has itself
  (`own_getters`), such as those of the namespace objects that bundlers make
  for ES modules. A read of such an object is an accessor site with the getter
  as its target, and has the types that the getter returns. It exits if the
  probe misses.

**Rows and slot placement.** A layout's row lists its fields by slot.
The row of a constructor starts with the rows of its `.call`/`.apply`
delegates and of the parent that it calls with `super(...)`, wherever the
calls sit (`SUPER_FIRST`), so that subclasses share the base's fields at the
same slots and one range guard covers them all. The parent of a class and
the object that `super.f` reads from are found in the snapshot
(`likelier/supers.rs`), or from the class's definition. The fields that a class
declares come next: the constructor calls a function per field, and the
analysis finds each from the class's bytecode
(`likelier/initializers.rs`). Its own writes and init delegates
(`this.m(...)`) follow in order. A constructor that adds a computed name or
a private accessor has no row, because the analysis doesn't know which name
takes the slot. Private fields have names (below).

Construction order need not match the row. The engine hook
`shapeForAdd` (`docs/INTEGRATION.md`) lets the runtime choose the slot
of a new property, and `NightShapeForAdd` places a plain data property
in its row slot if that is a fixed slot and SLOTS still holds. For a
name the row lacks, the position comes from the rows that extend it,
where they agree. The resulting shape is *permuted*: slots may be holes
holding undefined. The visible property order is unchanged.
Consequences:
- A slot span covering the row does not prove every field is present.
  Every stamp gate counts properties on a permuted shape
  (`night_runtime_slots_covered`).
- Compiled add arms replay a permuted transition only where it skips no
  slot, except `init_field`, which fills the skipped slots.
- An add that deviates from the prediction clears SLOTS
  (`NightAddPropCheck`).
- An add past the object's own layout, of a name that no layout predicts for
  it, keeps SLOTS: the object's own fields haven't moved. It makes the object
  ineligible for a restamp to a longer layout. Compiled add arms and the
  runtime do the same.

An object literal of a predicted layout is allocated with a fixed slot
per row field (`lit_nslots_in`): a field in a dynamic slot would clear
SLOTS on every allocation.

**Private names.** Evaluating a class makes a symbol for each private field and
one for the brand of its private methods, in environment slots of the class's
scope that nothing else writes. The analysis gives each such slot a name
(`likelier/privates.rs`), which has a place in rows and claims like any other.
- A name stands for one symbol. If the snapshot has one environment of the
  scope, that is its symbol. If it has several, the scope has no names, and its
  accesses are generic. If it has none, the names stand for the symbols of the
  first environment that compiled code checks
  (`night_runtime_adopt_private_names`). They never change after that, and the
  runtime keeps the symbols alive.
- A read of the slot (`GetAliasedVar`) is `check.private`: the environment has
  the symbol of the scope's first name. The symbols of a scope are made
  together, so this proves the other names too. Another evaluation of the class
  exits. No fence ends the fact.
- After the check, an access with the symbol as its key is built as an access of
  the name. The verifier requires the check on every path to an op that uses such
  a name as a key.
- `CheckPrivateField` is a constant (`private.has`, `private.lacks`) if the
  receiver's layout has the name in its slot, or if the receiver is under
  construction, since its fields are then known exactly. Otherwise it is
  `private.check`, which runs no user code. A name that isn't in the row of
  a published object may still be there, because a derived class can add its
  private fields to any object that its base class returns.
- The property of a private field isn't enumerable, and it is defined rather
  than assigned. It can be added to an object that isn't extensible, and freezing
  doesn't change it.

**Restamps.** A `restamp` at the return of an init delegate or fill
script advances an object from a prefix layout to its full one. Slots
stay put, so facts about the prefix stay true. The stores to the other fields
were only checked against the prefix's class, so TYPES needs a check of their
values. A published object with a value of another type isn't advanced.
The object's key does change, so the builder drops a claim that admits
only the prefix before each op that can run a script
(`demote_unstable`).

**CLOSED and predicted methods.** A predicted method read
(`method_sites`) is one whose receivers' rows all lack the name and
whose value is exactly one scripted function.
- CLOSED is set where an object holds exactly its row (`publish_layout`,
  and the stamp gates where SLOTS holds and the span is the row's
  length), and only for `closed_layouts`: layouts whose class the
  analysis never sees hold another property. Objects that grow by
  design would each clear the bit and bump the epoch.
- Any add to a CLOSED object clears it and bumps the epoch, since all
  its row is already there. SLOTS's clear takes CLOSED with it, so CLOSED
  implies SLOTS.
- `method.load` tests CLOSED and that the receiver's `BaseShape`, which
  has its prototype, is the one its method cell is armed for, and yields
  the function, typed
  `Function(script)`. On a miss, the runtime may arm the cell
  (`night_runtime_method_arm`); failing that, the read goes through the
  IC and guards the script, exiting after the read. Both arms join typed,
  so the call needs no callee guard.
- Arming finds the holder of a tenured compiled function on a chain of
  native, tenured, resolve-free prototypes, and marks the property
  constant through the holder's `ObjectFuse`. The engine hook
  `objectFuseInvalidated` unarms the cells when the property is written,
  deleted or redefined, when the name is added to a prototype below the
  holder, or when a prototype on the chain changes. A major GC zeroes
  every cell.
- Where the method's own `this` claim covers the site's layouts, the
  receiver is guarded to that claim first, exiting before the read. The
  inlined method is then built for a typed `this` with no guard of its
  own (`ThisObj`).
- `path.load` reads a path of one to four properties from a global
  (`A.b.c`) at once, from a cell that holds the value at its end. The
  cells follow the method cells in their region (`collect_paths`
  allocates them, and reads of the same path share one). A hit doesn't
  read the global or any object on the path. On a miss, the runtime may
  arm the cell (`night_runtime_path_arm`), and failing that, the global
  and each property are read as usual.
- A path cell is armed while the global's value fuse (`gGlobalVals`) is,
  and while each property on the path is an own data property that its
  object's `ObjectFuse` tracks as constant. A write to the global unarms
  the cell in the runtime (`UnarmPathsFrom`), so compiled stores to such
  a global (`path_roots`) always call it if the value changes. The
  `ObjectFuse`s unarm it like a method cell, and a major GC zeroes it.
- An `ObjectFuse` makes writes to its object slower. A cell is therefore
  only armed if nothing in the objects on the path has changed over 100
  reads. When it is armed, each of these objects gets a shape that no
  other object has. A store to one of them can then be cached by shape
  once its `ObjectFuse` has the property marked as not constant
  (`NightPopulateInlineSetIC`).
- A path through an object with a class word isn't cached, since typed
  stores to it check that word and not the shape. An object literal with
  properties usually has one.

### 4.4 GC

- **GC is below MIR's abstraction level.** `Obj`, `Str` and `Val` are
  managed and may be live across anything.
- **`Raw` values may not be live across a may-GC op** (validated).
- **Rooting happens during lowering**, only at may-GC ops and only for
  what is live across them:
  - Each managed value that may be live across a may-GC op gets a home
    slot in the rooting area. Values never live at once share a slot: in
    SSA two values interfere iff one is live at the other's definition,
    so greedy coloring in dominance order is exact.
  - The lowering tracks where each managed value is: in a register (a
    waffle value), in its slot, or both. Before a may-GC op, each live
    value not yet in its slot is stored, boxed. An SSA value never
    changes and the GC updates the slot in place, so it stays stored.
  - After the op, register copies are dropped and reloaded at the next
    use.
  - At a block entry, locations are decided from the edges already
    lowered. A value that may cross a may-GC op before a back edge
    enters only in its slot, so a loop stores it once. Where a loop can
    GC only off its expected path (`gc_only_off_path`), values stay in
    registers and the exceptional edge reloads them. This is only a
    placement choice.
- **A GC scan covers the slots up to the highest one in use** (at least
  what the enclosing cycle needs). Every scanned slot must hold a valid
  Value, so a slot that may hold stale bits is cleared before the first
  scan that covers it on each path. A loop that may GC has its slots
  cleared on its entry edges.
- **Retention.** A slot that holds a dead value is not cleared, so the
  value may outlive its last use within the activation. Conversely,
  baseline keeps a local's value alive until the local is overwritten.
  MIR matches this with *retaining stores*: the builder puts
  `frame.store`s of the managed locals before each may-GC op
  (`retain_locals`), and the lowering emits one only where the op can GC
  and the frame does not hold the value already. Stores that weren't
  emitted before their inline frame was left are dropped, since another
  frame can be in its place.
- **Pretenuring.** Each object or array literal has one of the engine's
  allocation sites, and compiled code counts its nursery allocations. If a
  minor GC promotes at least 90% of a site's objects, the site allocates from
  the tenured heap's free lists from then on, also inline. If a major GC
  finds that less than half of the recently allocated tenured cells survived,
  the sites use the nursery again. `new` and closures always use the nursery.
- **Limitation.** Retention is not exact across an exit at a pc where
  the local is dead: the exit leaves the frame slot as the last
  retaining store left it. Exact retention would need dead home slots
  cleared.

### 4.5 Fences versus predictions

**The invariant.** At each bytecode boundary, MIR's state is at least as
strong as the prediction in the components that define the tier: tags,
object-ness, typed-array kind, and class at loop headers. Tags and kinds
are invariant, so only killable components can go dead. Two things can
weaken them:

1. **A predicted kill, then a local re-guard.** The prediction also says
   the component may be invalidated. It is dead until the next use,
   whose guard (§8) re-establishes it or exits.
2. **Forbidden: a kill that contradicts the prediction.** MIR would then
   run weakened for a scenario the prediction excludes.

**Rule: every kill is either predicted or dynamic.** A static kill needs
a **prediction witness** that covers it. Otherwise the op must report
dynamically, putting the kill on `ok_dirty`. When reality contradicts the
prediction, code leaves MIR; it does not absorb the contradiction as a
silent weakening.

A witness is a validator-only side table of what each op may invalidate.
The validator checks every static kill against it, so passes that add
fences are checked too. Lowering and optimization never read witnesses.

### 4.6 Field type claims: what `TYPES` can guarantee

**The claim.** Each field of a layout carries its full predicted tag set
(`layout_field_types_in`): every primitive class plus object-ness, or no
claim where an unknown value may flow in. A field that seems to hold only
primitive values has none either if a call passes the constructor a value of
unknown type for it. Under a set TYPES bit on a
valid stamp, a load's result has that type with no check.

**Why a child's layout is not in the claim.** A child's identity is
wiped by structural changes to the child, which never touch the parent.
Keeping the parent's claim sound would need child-to-parent backlinks.
Only a child's immutable components (kind, script, singleton) could be
claimed. *Limitation:* they are not; a loaded object is an `Obj` of no
known kind until a guard, and a function-valued field's script comes
from a guard or from `method.load`.

**Maintenance.** TYPES stays set only if every writer conforms:
- **Engine stores** clear TYPES on every store
  (`kStoreClearMask`). The engine does not know which field it writes.
  SLOTS is untouched: a value store moves no slot.
- **Compiled stores to a known field** carry each expected class's
  claim (`field_types`) and keep TYPES iff the value conforms, by its
  type or its tag. A nonconforming value on a published object goes to
  the engine, which clears the bit and bumps the epoch, so the op
  reports dirty. On an object under construction the bit is cleared
  inline: no guard can have passed on it. A store with no known field
  drops TYPES.
- **Helper stores** keep TYPES where the value conforms: the compiled
  store vouches for it (MIR by `field_types`, baseline by
  `field_classes`), or the helper checks the claim (`NightStoreConforms`).
  A vouched store keeps the bit only where it runs no JS (`PlainStore`
  and the replays).
  A store with a computed key keeps it if the layout has no field of that
  name (`TypesOmitKey`), as does a definition by `Object.defineProperty`.
- **Element stores** touch no claim: arrays aren't stamped.
- **Stamps.** Allocations seed TYPES, and stamps and restamps keep it,
  for any layout with a typed field (`layout_types_bit`, shared by the
  MIR and baseline tiers, so an object built in either carries the same
  bit). A snapshot object is stamped with a row of its constructor that
  it matches exactly, with TYPES iff every field conforms.
- **Missing fields.** An object can have TYPES although it lacks a field of its
  layout: a constructor can return early after an unpredicted property took the
  field's slot. The stamp only counts the slots. Such an object doesn't have
  SLOTS, so a guard for TYPES must also ask for SLOTS.

A build with `-DNIGHT_CHECK_TYPES=ON` checks these rules at run time (see
"Checking field types" in `README.md`).

A demotion is permanent until a restamp, so an object written once by a
nonconforming path fails its `types` guards from then on.

## 5. The MIR/baseline boundary: exits, onramps, throws

State at a pc is the baseline frame plus the static operand depth
(`docs/BASELINE.md`). The MIR body is the script's table entry; the
baseline body is a second function.

**Boundary rule.** A value crossing from MIR is any boxable
representation, boxed on the way out. A value crossing into MIR is
`Val(⊤)`, and knowledge of it is re-established by ordinary MIR guards.

### 5.1 Exits

```
exit pc, this, [args…], [locals…], rval, [stack…]
```

- **The arity is fixed by the script:** all formals, all locals, the
  rval, and the operand depth at `pc`.
- **The frame is not written through.** Formals, locals and the rval
  stay in their own representations, and an exit writes every slot live
  at its pc. Dead slots are `const.val dead` and stay as the frame has
  them. Exceptions, kept current in the frame:
  - formals that a mapped `arguments` aliases (`write_through`);
  - the env slot;
  - retaining stores (§4.4), which are not complete.
- **The env slot is not an operand.** The entry writes it: the callee's
  environment, or the one `env_setup` makes. A scope's entry stores the
  new environment (`env.set`) and its exit restores the parent
  (`env.pop`), so baseline finds the current one after any exit or
  throw.
- **Resume rule:** an exit to an op's own pc is allowed only if no
  observable part of the op has happened. Otherwise it targets the next
  pc, with the op's result on the stack.
- **An exit writes the frame**: every live operand, boxed, unless its slot
  holds it already. The lowering tracks the contents of the slots
  (`framed`): `this`, the formals and undefined locals from the function's
  entry on, the whole frame from an onramp or a generator's resume on, and
  the values of `frame.store`s. Untouched formals and locals are therefore
  not written.
- **One exit hub per function.** An exit passes it the resume number
  (BASELINE.md §4), which the hub writes with the onramp backoff. If the
  activation entered MIR at the function entry, it calls the baseline
  body with `ARGC_RESUME_BIT` and returns its result. If it entered by an
  onramp, it returns `ERR_DEOPT` to its baseline caller, which resumes
  itself. A JS frame therefore never uses more than three native frames.
- **Stack overlap.** MIR's rooting slots and callee frames lie above
  baseline's fixed frame and locals, overlapping its operand slots. MIR
  never reads those while it runs: an onramp reads them before anything
  is spilled, and an exit writes every one below its depth.
- **Liveness pruning.** Backward liveness over the bytecode decides
  which of `this`, formals, locals and rval are dead. A dead slot is not
  written. Consequently a dead local does not keep its object alive
  in MIR (`tests/jit-test-excludes-mir.txt` lists the tests that depend
  on it).
- Exits need no parent-frame chain (§5.5) and no virtual-object recipes:
  a replaced object is rebuilt on the exit edge with ordinary allocation
  ops.

### 5.2 Onramps and loop preheaders

- **Onramp roots exist only at loop headers** (and function entry, and
  generator resumes). Elsewhere, code rejoins within MIR.
- **MIR declares its loops**: header and preheader, from the bytecode
  loops. A loop's body is every block that reaches a latch without
  passing through the header, which is well-defined even where the CFG
  is irreducible. The validator requires that the preheader `P` jumps
  only to the header and is its only predecessor from outside.
- **`P`'s params** are the frame state at the header pc, typed with the
  state there, class claims included. It is not weakened to ease
  reentry. LICM hoists to `P`.
- **An onramp root `O`** is another root of the CFG. Its params are the
  frame state, all `Val(⊤)`. It guards each up to `P`'s param type and
  jumps to `P`; a failing guard exits at the header with `O`'s own
  params.
- **Which headers get one.** Every outermost loop, whose root needs no
  dispatch (§5.4). An inner loop's root side-enters the loops around it, so
  it gets one only if its outermost enclosing loop spans at most
  `--mir-inner-onramp-bytes` bytecode bytes (default 400) and the
  function has no inlined callees and no elided `arguments` object.
- **Lowering.** Baseline calls the MIR body with its own `sp` and
  `ARGC_ONRAMP_BIT`, the header's pc in the resume slot. The MIR entry
  dispatches to `O`, which loads its params from the frame.
- **Progress:** a failure in `O`, or in a guard hoisted to `P`, exits at
  the header with the backoff set, and baseline runs iterations before it
  tries again. There is no livelock.
- **Function entry** is the same construct at pc 0: a root taking the
  callee, `this` and the formals, with guards from `arg_types`.

**Generators and async functions.** A yield (`InitialYield`, `Yield`,
`Await`) is `gen.suspend`, a terminator with an exit's operands. The
lowering writes the frame (a dead local as undefined, so an out-of-scope
binding is not kept alive), saves it into the generator as baseline's
`gen_suspend` does, and returns the yielded value.
- Each yield's landing is a `Resume { index, pc }` root: the frame as
  `Val(⊤)`, guarded up to the types at the yield. A miss exits at the
  landing.
- The body's entry recognizes a resume by its generator-closing magic
  `this` (`EnterNightResume`), dispatches on the resume index, restores
  the frame (`gen_restore`), pushes `[sent value, generator, resume
  kind]` and enters the root. An index with no root (a yield in catch
  code) goes to baseline's dispatch with the descriptor untouched.
- A call of `Generator.prototype.next` on a suspended generator enters the
  compiled body directly (`gen_next_arm`). `night_runtime_gen_next_stage`
  writes the same frame as `EnterNightResume`, one slot above the generator,
  which stays rooted there. If the body throws,
  `night_runtime_gen_next_finish` closes the generator, as the self-hosted
  function would.
- `EnterNightResume` handles a pending interrupt after the body returns.
  While one is pending, `night_runtime_gen_next_stage` returns 0 and no await
  is skipped, so a loop of yields or awaits gets there.
- The body saves and restores up to 16 locals and operands inline
  (`GEN_INLINE_MAX`). It calls the helpers for more, for a restore while the
  zone needs pre barriers, and for a save of a nursery cell in a tenured
  array.
- A resume's path re-enters its loop at the header past the preheader.
  The validator allows that for blocks a `Resume` root reaches, and the
  loop passes leave such loops alone.

### 5.3 Throws

- **Any op that can throw has an `err` successor.** Those of one
  bytecode op share one throw block, ending in `exit.throw` with the
  state from *before* the op, which dominates every throwing point in
  it. The block needs no params. It first makes the objects that
  baseline's frame has and this one doesn't: the arguments object, and
  literals that `sroa` or `pea` left out.
- If no handler or iterator close covers the pc and the script is not a
  generator (`throw_returns`), `exit.throw` returns the error to the caller.
- Otherwise it lowers like `exit`, with the resume word in mode throw.
  Baseline runs its own landing for the pc: iterator closes, env unwinding,
  then the handler or the error return.

Try/catch is thus supported, and MIR has no exceptional control flow.
Catch code runs in baseline.

### 5.4 Reducibility

MIR has no reducibility invariant, but Wasm needs one. After the lowering,
`make_reducible` (`wasm/reducible.rs`) finds the loops with several entries
and gives each a dispatch block as its header. All entries, and the back
edges to the original header, go there with a label that selects the target.
The dispatch runs once per iteration of the loop that was side-entered, not
of the loops inside. No code is duplicated.

waffle has its own reducer, which duplicates code. It is not used, since the
number of copies can be exponential in the number of loops.

### 5.5 Inlining

- **Splicing** (`wasm/mir/inline.rs`). The callee `K` is built
  standalone by the same builder, then its blocks are copied into the
  caller, renaming values and remapping module entities. The entry
  root's params become the call's operands, onramp roots are dropped,
  `return`s become edges to the continuation, and throws (nothing in `K`
  catches) become edges to the call's throw block.
- **The inline frame** is space for a baseline-format frame of `K`, at a
  fixed offset above the caller's. It is not kept current while MIR
  runs; it holds only what the GC needs, and exits write it whole.
- **An exit inside `K` finishes `K` in baseline** (`exit.inline`). The
  exit writes what the frame doesn't hold yet, and the frame's hub writes
  the resume number and calls `K`'s own entry
  with `ARGC_RESUME_BIT`, which a MIR main body forwards to its baseline
  body. The caller then continues in MIR, as after a call: `ok_clean`
  where the epoch did not move, else `ok_dirty`, or `err`. Exits with the
  same continuation share the code after the call. No caller
  state is lost, and no multi-frame deopt is needed.
- **Eligibility is a property of the script alone** (`inline_eligible`):
  at most `INLINE_MAX_BYTECODE` bytes, no generator or async body, no
  mapped formals, no handler or close, and no separate environment. A
  class's field initializer may have one,
  for a closure that uses `this`: it makes the environment as its first op
  (`call.env`). `K`'s baseline body accepts resumes at the pcs of the
  exits in its inlined copies (BASELINE.md §4). The
  constructor of a class without a heritage clause is only inlined at a
  `new`. A call of it throws, so a call never goes directly to its body
  (`Module::class_ctors`).
- **Guards.** The callee is compared by script (`guard.script`): a
  function class, the script slot, and a compiled script, with a cell
  that records a callee and its shape once they passed the whole test.
  A new closure of that shape needs only the script test. A miss runs the
  ordinary call; a site may chain several targets. A callee whose type
  proves its script (§3, §4.3, a known closure) needs no guard.
- **Context.** A callee build depends on the closures the call passes
  for its formals, the construction state or proven layout of its
  `this`, and where it is inlined (`callee_ctx`). If the callee has a
  loop, the call checks these closures' scripts once, before
  `inline.enter` (`check_closures`), and the types of the formals prove
  them in the loop. A miss runs the ordinary call. A caller keeps its
  `Obj` facts across a splice in which every kill exits; a callee with a
  fence demotes them.
- **Admission** (`admit`), in order:
  - nesting depth 8 below a call site in a loop, else 4;
  - `MAX_INLINE_SITES` (8) spliced targets per function, nested ones
    included, counted depth-first;
  - no splicing into a function that uses `arguments` (other than
    forwards that elide it), mapped formals or, unless it is a
    self-hosted builtin, actuals. A site covered by a handler is no
    exception: a throw from the callee takes the call's throw exit, and
    baseline runs the handler;
  - fuel: past 25,000 MIR instructions only callees of at most 160
    bytes, up to 60,000;
  - at most `MAX_INLINE_TARGETS` (4) targets; a target's bytecode at
    most 150 bytes, 200 in a loop, or 500 at a polymorphic site;
  - no loop-bearing callee under a loop;
  - an array builtin (below) may have up to `INLINE_MAX_BYTECODE` bytes,
    and a loop under one loop of the caller (`MAX_BUILTIN_NEST`);
  - for a construct, one target whose transitive cost
    (`splice_closure_cost`) is at most `CONSTRUCT_CLOSURE_CAP`.
- **Array builtins.** The analysis doesn't resolve self-hosted callees.
  If a call passes a known closure, the name of the property the callee
  was read from predicts it (`array_builtin`): `a.map(x => …)` inlines
  `Array.prototype.map`, and the closure into it. For `forEach`, the
  analysis may have seen a map or a set (`coll_callback_sites`). The
  script guard covers a wrong prediction. In self-hosted code,
  `intrinsic_call` folds `ToObject`, `ToLength` and `IsCallable` for the
  usual operands, makes `ToInteger`, `SubstringKernel` and `Math.min` and
  `Math.max` of numbers separate operations, and calls native intrinsics
  without classifying them (`call.intrinsic`).
- **Elements read early.** `if (k in O)` before a read of `O[k]` loads the
  element (`in_elem`), and the read uses it (`elem_or_get`). In
  `Map.prototype.forEach`, `table.next` returns the key and value of an
  entry, which the function otherwise reads from an array that the
  intrinsic fills. If they fail, they pass on a hole in place of the
  value, and the read runs as usual.
- **Constructs.** `new F(…)` of a site's one constructor checks that the
  callee is that script's function and a constructor (`fn.is_ctor`),
  makes `this` (§2.3) and splices the body. The result is the body's
  value if an object, else `this`.
- **`super(…)`** inlines the parent's constructor (`inline_super`), guarded
  by script like the callee of a `new`. The constructor of a derived class
  has no object until then. The innermost `super` call allocates it with
  the prototype of `new.target`, for the layout of the class that is
  constructed (`SuperAlloc`), and each constructor on the way adds its
  fields to it. In an inlined `new`, this is the called class. Any other
  constructor expects its own class, and checks the script of `new.target`.
  If it is the constructor of a known subclass (`subclass_ctors`), the generic
  construct allocates for the layout of that class. Any other parent or
  `new.target` takes the generic construct without a layout. If the outermost
  parent of a class is a native function such as `Array`, that function allocates
  the objects, and the analysis doesn't give the class a layout. A default
  constructor's `super(...args)` passes on the arguments of the `new`
  without an array, if their number is known.
- **`super.f`** reads from the prototype of the home object (`super.base`)
  as a data read, or calls the getter that the accessor cache has.
- **`T.apply(this, arguments)` and `T.call(…)`** with the pristine
  builtin inline their resolved targets over the frame's actuals or the
  call's arguments.
- A callee that reads its actuals gets them all in its frame
  (`InlineFrame::argc`).
- **Stack layout.** Caller frame, rooting area, inline frames, then real
  calls' frames. An inline frame overlays the rooting slots that no
  value live in its region has. Inline frames that aren't active at the
  same time overlay each other. `check_frames` declines a function if an
  instruction could overwrite a frame that is used later.
- **What `inline.enter` writes** (`Fixed`). The GC scans the frame up to
  its top, below the fixed slots `K` never reads while MIR runs. A
  construct, or a callee reading its arguments object or new.target,
  gets all the fixed slots; one that sets its environment, the env slot;
  any other, none.
- **Lazy frames** (`LAZY_INLINE_FRAMES`). For a frame that nothing reads
  from memory while MIR runs, `inline.enter` writes only the callee
  slot. The first GC point on a path in the frame, or in a frame inlined
  into it, sets `this`, the formals and the locals that hold no retained
  value to undefined (`materialize`); live values are rooted in home
  slots anyway. `unmat` tracks which frames are still unset along each
  path (a union at merges). A loop that may GC has them set on its entry
  edges. An exit sets its ancestors' frames like that, and writes its own
  whole. Covered by `tests/jit-test/night/mir-inline-lazy-frame.js`.
- **Site words** (`SiteWord`). Each GC point (`root`) stores the site word
  of the current frame and, in an inlined callee, of each frame it is
  inlined into. `inline.enter` doesn't store them, so a callee without a
  GC point has no cost. `js.apply_fwd` adds the number of forwarded
  actuals to its frame's word at run time.

## 6. Effects and memory

- **Every op has an effect summary** (`Effects`), computed from its
  opcode and operand types: regions read and written, may-GC, may-run-JS,
  may-throw, and its kill pattern.
- **Alias regions** (`mir::module::Region`):
  - `Field { name, keys }`: a named field of objects of those layouts.
    `keys: None` is a named access on an unproven receiver and overlaps
    every `Field` of that name.
  - `Elements(root)`, `ArrayLength(root)`: by array class region, proven
    by the receiver's stamp. `None` overlaps every one of that kind.
  - `TypedArrayData(kind)`, `TypedArrayLength`.
  - `Global(binding)`, `Env(slot)`.
  - `FrameEnv`: the frame's current environment. Only this frame's scope
    ops write it, so `Unknown` does not cover it, and environment reads
    hoist past calls.
  - `Unknown`: every other region.
- **An access gets a specific region only when the receiver's type
  proves it.** The same SSA ref is must-alias. Otherwise two accesses may
  alias only if their regions overlap.
- **Two kinds of fence.** An unknown-alias store (or may-run-JS op)
  clobbers all remembered memory. An unknown-alias load blocks only
  dead-store elimination and sinking across it. These are separate from
  §4's type fences.
- **A clean edge protects types, not memory.** It says only that the
  epoch did not move, and a getter can write a field without moving it.
  Memory knowledge does not cross a generic op; precise effects come
  from typed ops and the data ops (`docs/MIR-MEMORY.md`).
- **Effect word.** Every MIR and baseline body returns `FLAGS_ALL`.
  Clean versus dirty comes from the stamp epoch (§4.2) instead.
- **Limitation:** arrays aren't stamped, so their accesses get wildcard
  regions.

## 7. Opcode set

The set is the `Opcode` enum in `mir/ops.rs`, with mnemonics in
`mir/print.rs`. **(T)** marks terminators. Those with `fail` leave before
anything observable; those that can throw have `err`.

- **Constants:** `const.val`, `const.i32`, `const.f64`, `const.bool`,
  `const.str`, `const.obj`.
- **Conversions:** `box`, `box.double`, `unbox.*`, `i32.to_int`,
  `i32.to_f64`, `int.to_f64`, `weaken`.
- **Guards and checks (T):** `guard.unbox.*`, `guard.tags`, `guard.kind`,
  `guard.layout`, `guard.ctor`, `guard.singleton`, `guard.script`,
  `guard.range`, `int.to_i32`, `f64.to_int_exact`, `check.fuse`,
  `check.binding`, `check.binding.write`, `check.binding.fn`,
  `check.native`, `check.private`, `method.load`, `path.load`,
  `accessor.probe`.
- **Control (T):** `jump`, `br`, `switch`, `switch.str`, `return`, `exit`,
  `exit.throw`, `exit.inline`, `gen.suspend`, `unreachable`.
- **Numeric:** `i32.{add,sub,mul,rem}.ovf` (T; `mul` fails on -0, `rem` on
  a zero divisor or -0), the `.wrap` forms, `int.*`, `f64.*`,
  `i32.{and,or,xor,shl,shr}`, `i32.ushr`, `to_int32`, compares, `math.*`.
- **Generic JS ops:** `js.*`, lowered to inline arms over the runtime's
  helpers. Most are (T) with clean/dirty edges and kill everything on
  the dirty one. `js.rt.*` are the operations with no inline form, over
  baseline's helpers; with them the builder covers nearly all JSOps.
- **Split ops (T):** `getprop.data`, `setprop.data`, `getelem.data`,
  `setelem.data`, `prim.*`: the generic op where it runs no user code,
  failing where it would (`docs/MIR-MEMORY.md`). An element read whose value
  the program tests, or changes by `|=` (`layout::tested_elems`), goes on with
  `getelem.data` where `load_elem` fails, so that a read past the end of an array
  doesn't exit.
- **Objects:** `load_field`/`store_field` (T), `load_slot`/`store_slot`,
  `init_field` (T), `publish_layout`, `ctor.stamp`, `ctor.publish`,
  `restamp`, `stamp.fresh`, `create_this`, `new_this`, `new_this.init`,
  `lit.new`, `lit.init`, `load_elem`/`store_elem` (T; `store_elem` may
  also append), `load_ta`/`store_ta` (T), `length.{array,string,ta}`,
  `object.lit`.
- **Globals and environments:** `load_gname`, `store_gname`,
  `global.object`, `global.lexical`, `env.current`, `env.parent`,
  `env.load`, `env.store`, `env.set`, `env.pop`, `env.callee`,
  `call.env` (T).
- **Frames, arguments, iteration:** `frame.store`, `frame.callee`,
  `frame.new_target`, `inline.enter`, `args.*`, `iter.*`, `table.next`.
- **Private names:** `private.key`, `private.has`, `private.lacks`,
  `private.check` (T).
- **Calls (T):** `call`, `call.iter`, `call.intrinsic`, `call.eval`, `construct`,
  `js.apply_fwd`. A call of a proven script goes to its body with no
  classify (`js_call_proven`); others classify the callee, with direct
  arms for likely targets. `js.apply_fwd` copies the function's actuals to
  the callee's frame if the `apply` is the builtin and the target is
  compiled, and calls the helper otherwise.

The IR defines some ops the builder does not emit, some of which the
lowering does not take: `call_direct`, `call_native`, `new_object`,
`new_array`, `elements_ptr`, `str.char_code_at`, `const.obj` and
`guard.singleton`.

## 8. JSOps to MIR

The builder (`wasm/mir/build.rs`) is a function of (JSOps, facts) that
produces a MIR body or declines (§11). It interprets the bytecode
abstractly, with the operand stack and locals as SSA values.

- **Slot types** (`Ty`). Each frame slot is a raw `I32`, `F64` or `Bool`,
  a `Val` with tags, `Obj` (layouts proven by a dominating guard),
  `ObjHint` (proven before a fence), `Ctor`, `Native` (elements
  addressable), `Ta(kind)`, `Fn` (a known closure), or `Dead`.
- **Block entry types come from a fixpoint.** The builder runs over the
  script, recording the types that reach each block; where they are
  wider than the block's entry types, those widen and it runs again. The
  run where nothing widens is the result, so the type policy exists once,
  in the emitting code. Within a run a block joins all its forward
  edges, so only back edges call for another run.
- **Local-first guarding for killable components.** Every op that needs
  a layout or fact guards it immediately before, unless the operand's
  slot type proves it. The builder does not reason about which earlier
  guards still hold. Guard folding and hoisting do that, and the
  validator checks the result.
- **One rule for every object-typed value**, whatever its source: its
  type is what is proven. The predicted class is not in the type; each
  use that needs it guards.
- **Guard-at-defs for tags.** Formals, and the results of generic reads
  and calls, are guarded to the analysis's claim. A failing result
  exits at the *next* pc with the unguarded value on the stack.
- **Accumulators.** The analysis takes arithmetic on int32s for an int32,
  except where a value accumulates in a loop, a property or a global
  (`accum::accumulating_values`), which often leaves int32. Those are numbers
  with a double history.
- **Int-first speculation.** A number claim without a double history is
  int32 for formals, elements, names and closure variables
  (`SPECULATE_INT_FIRST`). Fields and call results are not: their claims
  miss doubles too often.
- **Numeric ops** take the int32 path (checked) if both operands are
  int32, the f64 path if both are numbers, else `prim.*` or `js.*`. If only one
  operand of a bit operation is known to be a number, the other is tested
  (`guard.unbox.to_int32`), and the `prim.*` only runs if it isn't one.
- **Elements.** Accesses predicted on arrays, with int32 keys, are
  `load_elem`/`store_elem` on a `Native` receiver, and those on one
  typed-array kind are `load_ta`/`store_ta`. The generic op serves holes
  and out-of-bounds indices, or an exit where no typed array can reach
  the site (`ELEM_LOAD_EXITS`). A loop-invariant receiver is guarded at
  the loop's entry. A Uint32Array's elements are doubles, which bit operations
  take as they are. A double stored in a Uint8ClampedArray takes the generic op.
- **Constant keys.** An element access whose key is a non-index string
  constant is built as the property access of that name.
- **`length`** is `length.string` for a proven string, and for a
  receiver with array evidence `guard.kind Array`, `length.array`,
  `int.to_i32`. The evidence is an array layout, or a site that only sees
  arrays, of whatever classes (`array_recv_sites`).
- **Narrowing.** A type test that a branch consumes narrows the value on
  the side it proves (`fuse_test`). `x instanceof C` makes `x` an object
  on the true side (`narrow_instanceof`); a primitive that answers true,
  through a custom `Symbol.hasInstance`, exits at the branch.
- **`arguments`.** The object is not made where it feeds only
  `T.apply(this, arguments)` forwards at proven sites, or where it is
  read only for its length and elements (`compute_args_reads`: no formal
  written or closed over, uses straight-line). An exit while it is
  elided makes it first. A mapped object is made at entry, before
  anything can exit, and formals are then read and written through it.
- **Environments** are read through the frame's env slot (§5.1). Direct
  eval is `call.eval` over the frame's environment.
- **`switch` over string constants** (three or more cases) is
  `switch.str`. From eight cases on (`SWITCH_BY_LENGTH_CASES`), its
  lowering branches on the string's length first.
- **Witnesses** are attached to every op with a static kill (§4.5).

## 9. MIR to waffle

For each script (`wasm/mir/mod.rs`):

1. Build, optimize and verify the MIR (`prebuild`, which depends only on
   the analysis, so scripts run in parallel).
2. Compile baseline with MIR's exit and throw pcs, and its onramp
   headers, as the resume set.
3. Lower MIR (`wasm/mir/lower.rs`) into its own function. The entry
   block forks on a resume (forwarded to baseline, for inline-eligible
   scripts), an onramp or a generator resume, else enters the entry
   root. Blocks are lowered in reverse postorder.
4. Emit. waffle's backend reducifies the body (§5.4).

**Inline arms.** Each covers a helper's common case; anything else takes
the helper. Those whose correctness rests on an invariant:
- *Property gets* probe the IC's first way inline, then the module's
  shared probe (`night_ic_get`), then the miss helper, which fills the
  ways. Rows may hold a proven absence. A primitive receiver is keyed by
  a pseudo shape, and own-property tests have rows of their own. For
  `getprop.data`, the probe and the miss helper are one function
  (`night_prop_get_pure`), because the helper neither runs code nor allocates.
  In a cold script, reads outside of loops have no inline ways. A script is cold
  (`policy::Heat::Cold`) if it has known callers, but none that a loop reaches, and
  no loop itself.
- *Builtin getters* of sizes and flags (`map.size`, `view.byteLength`,
  `regexp.global`) read a word of the receiver. The runtime finds the engine's
  own getter on a prototype and records the shapes of the receiver and of that
  prototype in the site (`BuiltinGetRow`). It doesn't record a prototype on which
  a getter was changed before, because another change might not change its shape.
  Views of resizable buffers and the `DataView`s of detached ones take the
  runtime.
- *Property adds* replay a transition row (`set_ic_trans`): the old
  shape and every recorded prototype hop must match, and the add must
  not falsify a class-word bit. A CLOSED receiver goes to the helper.
  Named adds use the site's row, then a global table keyed by shape and
  atom, as `obj[atom] = v` does (`elem_add_arm`).
- *Shared stores.* Outside of loops (`shares_code`), a property store calls
  `night_prop_set` (`mir/outline.rs`), which does the work of all these arms and has
  the barriers. The site passes the address of a descriptor with the atom, the types
  that the classes predict for the property, and the predicted adds. The call of the
  runtime after a miss stays at the site, with its rooting.
- *Shared calls.* Outside of loops, a call of any callee calls `night_call`
  (`mir/outline.rs`), which classifies the callee, enters its body or calls the native, and
  returns whether a stamp was demoted or an exception was thrown. The site has the
  rooting, the direct call of a single likely callee and the arms for the builtins that the
  callee's property name allows.
- *Shared allocations.* Outside of loops, literals and closures come from
  `night_new_object`, `night_new_array` and `night_new_lambda`, which allocate from the
  site's cell or call the runtime. They may collect, so the site roots what is live first
  and reloads it afterwards. A literal's properties are defined by `night_lit_init`, which
  doesn't collect. After a miss, the site calls the runtime. The environments of blocks and
  loop iterations always come from such functions (`build_block_env`). Constructors of hot scripts
  (`policy::Heat::Loop`) allocate inline, and so do all constructors for their `this`.
- *Stores* run the incremental pre-barrier and generational
  post-barrier inline and call the runtime only when they fire. The
  pre-barrier depends on the value replaced. It is left out only for a new slot
  or if the field's claim admits no GC thing.
- *Closure variables* (`env_slot`): an environment is non-extensible and
  made with as many fixed slots as fit, so a slot is fixed below
  `MAX_FIXED_SLOTS` and dynamic above.
- *For-in* (`iter_from_shape`) starts from the iterator the shape
  caches, if it is initialized and not active, there are no dense
  elements on the object or its prototypes, and the recorded prototype
  shapes still hold. The iterator is linked into the compartment's
  active list, and a nursery object gets the whole-cell barrier.
- *Iterator steps.* `iter.step` replaces the call of `next` in a `for-of`
  loop or a spread, and the reads of the result's `done` and `value`
  (`layout::iter_steps`), for the engine's Array, Map, Set and String
  iterators. An Array iterator over an array's values or entries is
  advanced inline (`array_iter_step`) if its shape and `next` are the ones
  the runtime armed. So are Map and Set iterators (`table_iter_step`),
  unless the entry after the next one is deleted. The arrays `[key,
  value]` are allocated inline too. A finished iterator takes the `done`
  edge, which skips the result object if the code only drops it
  (`layout::iter_dones`). Everything else fails to the call: other
  iterators and holes. The steps of an array pattern work in the same way
  (`layout::destructuring_steps`). `iter.start`
  creates the iterator in place of `iterable[Symbol.iterator]()`
  (`layout::iter_starts`) if the iterable is an Array, Map, Set or
  arguments object and the method is the engine's. Both fail while an
  interrupt is pending. Its callback can run script, so only the call that
  follows can handle it.
- *Spreads* (`layout::spreads`) of an array that passes the test below add
  its elements with one `array.append` and create no iterator.
- *Rest parameters.* The array of a rest parameter that is only used for
  its length and elements isn't made (`compute_rest_reads`), unless an exit
  needs it. The reads get the frame's actuals. Baseline stores the array in
  the slot of the first of these, so such a function has no onramps.
- *Array destructuring* (`iter.optimizable`) tests inline that the value
  is a packed array of the realm's plain array shape and that the realm's
  array iteration is unmodified (`check_packed_array`).
- *Regexps in string methods.* The bodies of the self-hosted
  `String.prototype.replace`, `match` and `split`, in both tiers, first call
  `night_runtime_regexp_builtin`. It runs the whole method if the string is
  primitive, the regexp is optimizable and not sticky, and the replacement is a
  string or a function. If the regexp has named groups, the replacement must be a
  string without substitutions. Callers don't inline these bodies.
- *Regexps.* A non-global, non-sticky `exec`/`test` runs the AOT matcher
  from compiled code (`regexp_match`). A failed match has no side effects. After a
  successful one, a helper updates the statics, and the generic path builds the
  result of `exec` from the match positions.
- *Concatenation* past the inline-string limit makes a rope in the
  nursery (`rope_concat`), while the zone allocates strings there. An
  addition that likely concatenates (`concat_sites`) tests for strings
  before numbers.
- *Builtins* called by name (`push`, `charCodeAt`, `Math.max`) are tested
  for where the callee was read from a property of that name, or its
  origin is unknown (`property_of`). In self-hosted code, the intrinsic
  `std_Math_max` counts as a read of `max`.
- *`load_elem` followed by an unbox* tests the unbox's tag first
  (`load_elem_unboxed`): a hole never has that tag.
- *Equality, ToBoolean, typeof* are decided by tag, class, pointer and
  string length where that suffices, under the emulates-undefined fuse
  where needed.

**Cells and rows hold raw GC pointers and are not traced.** A major GC
drops or refreshes them all. This is the whole invalidation strategy for
moved or reused addresses, and every fill path refills lazily.

**Diagnostics.** `--mir-stress N` makes every exiting guard also fail on
each Nth guard executed. `--mir-exit-census` counts exits, the guards
behind them, IC misses and slow paths; `--value-census`,
`--block-census` and `--root-census` count executed Wasm values, MIR
blocks and rooting stores. `--dump-tiers` reports the tier and decline
reasons of each script.

## 10. Optimizations that must work

Local-first guarding (§8) is acceptable only because guards fold (§10.1)
and hoist (§10.2). The optimizer is `mir::opt::optimize`: a fixpoint over
the passes below and those of `docs/MIR-MEMORY.md`, then `pea` and
`promote` once each (with the fixpoint again after each one), then
`rejoin` with one more round of guard folding, then `sink_to_exits`.
`forward_params` and `thread_jumps` clean up between passes. Textual tests are in `compiler/src/mir/tests/`, end-to-end ones
in `tests/jit-test/night/`.

### 10.1 Guard folding (GVN on guards)

`opt::fold_guards`.

- **The problem.** Guards are terminators, so merging two is *branch
  folding*, not value numbering.
- **Guard identity:** the kind, the static params, and the operand up to
  `unbox`. For `guard.layout`, also up to `box` and `weaken`.
- **The condition.** A guard `G2` is redundant given `G1` if `G1`'s
  output implies `G2`'s and could legally be used at `G2`: it dominates,
  and no fence on any path between kills its type. That is the
  validator's condition for the value being live there (§4.1), so the
  rewrite, a `jump` to `G2`'s `ok` block, validates by construction.
- **Implementation:** an available-guards forward dataflow. Gen is a
  guard's `ok` edge; kill is fences, by pattern, which covers kills on
  paths that merely rejoin; meet is intersection.
- **Implication is checked**, not assumed. `check.binding` folds only
  into a check that implies it (`BindingCheck::implies`). A stronger
  output goes on weakened to the folded guard's type, since an op's rule
  need not be monotone in its operands. `check.fuse` and `check.binding`
  are dropped at any op that may run JS, and `method.load` at any op
  that may run JS, write or kill.
- **Joins keep facts through param types.** If the fact holds for the
  value passed by every predecessor, the param's type includes it. A
  `guard.layout` of a boxed copy of such a param folds into the param
  while its claim is live.
- **Type-based folding.** A guard that its operand's type proves becomes
  a `jump`.

### 10.2 Guard hoisting into the preheader (LICM for guards)

`opt::hoist_guards`. A guard inside a loop moves to `P` when:
- its operand is loop-invariant;
- no fence in the loop kills its fact (a kill on an edge leaving the
  loop does not count; `check.fuse` and `check.binding` also need no JS
  in the loop);
- it runs on every iteration (its block dominates the latches), which
  avoids speculating a conditional guard.

The last two are judged on the loop as it would be with every candidate
hoisted, as a greatest fixpoint. A hoisted guard fails to an exit at the
loop header with the loop's entry state (`LoopEntry`), which is correct
because nothing in `P` has done observable work of the iteration. The
in-loop guard becomes a jump. Since onramps enter through `P`, hoisted
guards run on every onramp.

A loop whose preheader does not dominate its body (a side entry by an
inner onramp or a resume) is left alone. `method.load` is not hoisted:
its type is not killable. `opt::hoist_reads` hoists an invariant read
diamond as a whole, and `opt::licm` hoists pure ops and reads
(`docs/MIR-MEMORY.md`).

### 10.3 Fences and rejoins

The canonical case is `loop { a.x; f(); a.x }`
(`compiler/src/mir/tests/fence_rejoin.mir`):
- the first guard on `a` hoists to the preheader;
- the second folds on `f`'s `ok_clean` edge;
- on `ok_dirty`, the re-guard runs, and the join stays as strong as the
  clean path.

A loop containing a static fence keeps its post-fence guard in the loop.

**Proofs across a rejoin** (`mir/rejoin.rs`). A typed access whose
receiver has another layout runs an inline cache and rejoins (§4.3), so
the join has no proof about the receiver. If a later access tests the
same object for the same layout, with no fence in between that kills the
claim, the join gets a param: the receiver, typed with its layout, or
`null` if the inline cache ran. The later access tests that param.

### 10.4 Box, unbox and weaken cleanup

`opt::fold_unbox` folds `unbox(box x)` to `x`, through `weaken`s.
`opt::fold_to_int32` takes ToInt32 of the integer that a double was converted
from, such as the result of `>>>`.
`opt::sink_to_exits` makes a value that only exits use (a `box` whose
type no fence can weaken, `global.object` or `global.lexical`) in those
exits, so the hot path does not.

### 10.5 Memory: forwarding, RLE, DSE

Store-to-load forwarding and redundant-load elimination are
`mem::mem_vn`, over the regions of §6. With scalar replacement, partial
escape and loop-carried caching, they are described in
`docs/MIR-MEMORY.md`. Dead-store elimination is not done.

### 10.6 Numeric

- **Ranges.** `narrow_ints` gives each int32 param the hull of what its
  edges pass (an optimistic fixpoint with widening), and `fold_ints`
  removes the checks that ranges prove.
- **Onramps.** A loop param fed by an onramp has no range, however
  narrow the loop's entry path makes it. `onramp_ranges` guards the
  onramp's value (`guard.range`) into the range of the *header* param it
  becomes, back edges included. The preheader param's range would be
  wrong: it is the loop counter's start value, and every onramp would
  fail.
- **Truncation demand.** `trunc_demand` rewrites `.ovf` to `.wrap` where
  only ToInt32 sees the result (a product's -0 is 0 there). A bound on the
  exact result's magnitude keeps it under 2^53, so ToInt32 of the double
  result is the wrapping result. A check that narrows the range of a result is
  kept, since something may already rely on that range. Within an expression,
  the builder omits the check from the start (`accum::int32_demand`).
- **Exits recompute wrapped values.** An exit needs a value exactly, so
  `recover_at_exits` replaces a wrapped operand by its exact value,
  recomputed in doubles just before the exit. `trunc_demand` can then
  ignore exits that can be served this way.
- **Representation selection** is the builder's entry-type fixpoint: an
  int32 local stays an `I32` block param. There are two exceptions, since
  leaving int32 exits, and the onramp of an int32 loop param refuses a
  double. A local that a loop multiplies, or adds unbounded values to, is an
  `F64` param of that loop (`accum::accumulators`), unless the loop uses it as
  an int32. A product with a constant of at least 2^22 is computed in doubles.

## 11. v1 scope

A script is compiled by baseline alone (it is *declined*) when it is:

- a global (top-level) script;
- over 32 KiB of bytecode, or past 60,000 MIR instructions after
  inlining (`MAX_MIR_INSTS`). A MIR script carries two bodies, so size
  bounds protect compile memory and Wasm's function size limit;
- one whose MIR body exceeds Wasm's function size limit
  (`Options::body_size_limit`);
- a generator or async body that reads its actuals past its formals (a
  resume re-enters with none);
- one whose MIR fails the validator (`BUG: invalid MIR`), on which the
  builder or the optimizer panics (`BUG: panic`), or that the lowering
  cannot take (`lowering: …`). All three are bugs.

The builder also declines, by name, any op it has no case for, and a few
operand shapes, such as an `InitElemInc` or `GetActualArg` index that is
not int32.

**Size.** A MIR body takes 70 to 100 bytes of Wasm per byte of bytecode, about
three times as much as the baseline body beside it, and a few large scripts
have a large part of it. Calls inlined into scripts without loops add much
of the size. `mir::policy` therefore limits the size of a script's MIR body,
which it estimates from the number of instructions before the body is
optimized and lowered. The limit depends on what the resolved calls say about
how often the script runs (`Heat`), relative to the cutoff:

| script | limit |
|---|---|
| ran often, by the profile (PROFILE.md §1) | none |
| has a loop, is called from one, or was made by the Function constructor before the snapshot, without a known caller | 8 |
| reachable from such a call | 2 |
| no known caller | 1 |
| has callers, but none reachable from a loop, as far as is known | 1/2 |
| has callers, but none reachable from a loop | 1/4 |

The last two rows differ in whether a script without a known caller, other than the
top level, reaches the script by calls. It can be an exported function, or one in a
table, which may run often.

A script over 1/16 of its limit, or of the last row's for the last two, is built
again without inlining. It keeps its inlined calls if they add at most 30% to its
size and it is within the limit. If it is over the limit even without them, it
gets a baseline body only. That can make a script that runs often many times
slower, since baseline leaves many operations to the runtime.

A program whose MIR bodies take at most `--small-mir-bytes` has no cutoff. If its
bytecode suggests that they may take more, the bodies of all scripts are built
once to estimate their sizes. The cutoff is then `--mir-cutoff`, or a larger one
if the bodies still stay within `--small-mir-bytes`. In a program whose bodies
would take more than `--max-mir-bytes` even so, it is the largest one that stays
within that. `--stats` prints the cutoff and what it left out.

A script that is not inline-eligible (§5.5) is not declined; it is only
never spliced.

Known limitations, described in place: retention across exits (§4.4),
the object component of field claims (§4.6), wildcard regions for
unstamped arrays (§6), and dead-store elimination (§10.5).
