// Compiled code reads the sizes and flags of the engine's objects directly, from a row that the
// runtime fills for the shapes of the receiver and of the prototype with the getter. Check
// each kind of row, and the cases in which a row must not be used.

const reads = {
  size: o => o.size,
  length: o => o.length,
  byteLength: o => o.byteLength,
  global: o => o.global,
};
function check(o, name, want) {
  for (let i = 0; i < 10; i++) {
    let got;
    try {
      got = reads[name](o);
    } catch (e) {
      got = e.constructor.name;
    }
    assertEq(got, want);
  }
}
// Rows are only filled for prototypes that aren't in the nursery.
gc();

const map = new Map([[1, 1], [2, 2]]);
check(map, "size", 2);
map.delete(1);
check(map, "size", 1);
check(/a/g, "global", true);
check(/a/y, "global", false);

const buffer = new ArrayBuffer(64);
const ints = new Uint32Array(buffer, 8, 3), view = new DataView(buffer, 4);
check(ints, "byteLength", 12);
check(view, "byteLength", 60);
detachArrayBuffer(buffer);
// The view still has the shape in the row.
check(view, "byteLength", "TypeError");
check(ints, "byteLength", 0);

const resizable = new ArrayBuffer(8, { maxByteLength: 32 });
const tracking = new Uint16Array(resizable);
check(tracking, "length", 4);
resizable.resize(32);
check(tracking, "length", 16);

// A property that shadows the getter.
Object.defineProperty(map, "size", { value: "own" });
check(map, "size", "own");

// Replaced getters. From the second time on, the prototype keeps its shape.
const set = new Set([1]);
const original = Object.getOwnPropertyDescriptor(Set.prototype, "size");
for (const want of ["first", "second"]) {
  check(set, "size", 1);
  Object.defineProperty(Set.prototype, "size", { get: () => want });
  check(set, "size", want);
  Object.defineProperty(Set.prototype, "size", original);
}
