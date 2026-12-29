// The GC in the allocation of a symbol runs outside of a realm. It must still update the cell of a
// global binding that holds a nursery object. This test needs an engine with GC zeal.

let state = { n: 0 };
function next() { state = { n: state.n + 1, s: Symbol("s" + state.n) }; }

if (typeof gczeal === "function") {
  gczeal(7, 1);
}
for (let i = 1; i < 100; i++) {
  next();
  assertEq(state.n, i);
}
