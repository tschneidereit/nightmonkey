// Baseline code calls the getter that the runtime has recorded for a receiver's shape. Check
// receivers that share a shape but not their getter, getters that change or are shadowed, and
// functions that can't be called directly.

function read(o) {
  // An access that has no optimized code, so that the function continues in baseline.
  o.other;
  try {
    return o.x;
  } catch (e) {
    return e.constructor.name;
  }
}
function check(o, want) {
  for (let i = 0; i < 10; i++) {
    assertEq(read(o), want);
  }
}
const define = (o, get) => Object.defineProperty(o, "x", { get, configurable: true });

// Own getters of objects with one shape.
const objects = [1, 2, 3].map(v => define({ a: v }, () => v));
gc();
for (let i = 0; i < 30; i++) {
  assertEq(read(objects[i % 3]), i % 3 + 1);
}

// An inherited getter. From the second time on, the prototype keeps its shape.
const proto = define({}, () => 1);
const between = Object.create(proto);
const child = Object.create(between);
gc();
check(child, 1);
for (const value of [2, 3]) {
  define(proto, () => value);
  // The cache only takes tenured functions, and a major GC would clear it.
  minorgc();
  check(child, value);
}
define(between, () => "nearer");
check(child, "nearer");

const otherRealm = newGlobal({ newCompartment: false });
const getters = [
  [() => { throw new RangeError(); }, "RangeError"],
  [Object.prototype.toString, "[object Object]"],
  [otherRealm.eval("(function () { return Array; })"), otherRealm.Array],
];
for (const [get, want] of getters) {
  const o = define({}, get);
  gc();
  check(o, want);
}
