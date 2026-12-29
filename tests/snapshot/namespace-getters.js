// Bundlers make an object with a getter per export for each ES module. The analysis finds these
// getters in the snapshot. Check reads through them, getters that change after the snapshot, and
// other receivers at the same places.

const makeExports = getters => {
  const target = {};
  for (const name in getters) {
    Object.defineProperty(target, name, { get: getters[name], configurable: true });
  }
  return target;
};
const shapes = (function () {
  class Point {
    constructor(x) { this.x = x; }
    next() { return this.x + 1; }
  }
  let late;
  return makeExports({
    Point: () => Point,
    late: () => late,
    setLate: () => v => { late = v; },
    uninitialized: () => uninitialized,
  });
  let uninitialized;
})();
const inherits = Object.create(shapes);
const other = makeExports({ late: () => "other" });

function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}
function readUninitialized() {
  try {
    return shapes.uninitialized;
  } catch (e) {
    return e.name;
  }
}
const readLate = o => o.late;

function main() {
  for (let i = 0; i < 40; i++) {
    same(new shapes.Point(i).next(), i + 1);
    // The type of an export can change.
    const value = i % 2 ? i : "text";
    shapes.setLate(value);
    same(shapes.late, value);
    same([shapes, inherits, other].map(readLate).join(), `${value},${value},other`);
    same(readUninitialized(), "ReferenceError");
  }
  for (const [desc, want] of [[{ get: () => "changed" }, "changed"], [{ value: "data" }, "data"]]) {
    Object.defineProperty(shapes, "late", desc);
    for (let i = 0; i < 10; i++) {
      same(shapes.late, want);
      same(readLate(inherits), want);
    }
  }
}
