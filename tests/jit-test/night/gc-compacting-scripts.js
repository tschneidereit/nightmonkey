// Compiled code compares and calls scripts by address, so a compacting GC must not move them. This
// test needs an engine with GC zeal.

class A {
  constructor(x) { this.x = x; }
  get() { return this.x + 1; }
}
function sum() {
  let s = 0;
  for (let i = 0; i < 300; i++) {
    s += new A(i).get() + [i, 1].map(x => x + 1).length;
  }
  return s;
}
if (typeof gczeal === "function") {
  gczeal(14, 40);
}
assertEq(sum(), 45750);
