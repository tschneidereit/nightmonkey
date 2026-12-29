// These functions use their environment only to make a derived class, whose constructor
// gets it. The environment slot must hold an object, which the GC traces.
function A() {}
const name = "global";
let K;
const X = class extends A { constructor() { super(); this.n = eval("typeof name + name"); } };
function make(B) { return class extends B { constructor() { super(); this.n = 1; } }; }
function makeInFinally(B, r) {
  try {
    return r;
  } finally {
    K = class extends B { constructor() { super(); this.n = 2; } };
  }
}
const kept = [];
for (let i = 0; i < 50; i++) {
  kept.push(make(A));
  makeInFinally(A, { i });
  kept.push(K);
}
gc();
assertEq(new X().n, "stringglobal");
kept.forEach((C, i) => assertEq(new C().n, 1 + i % 2));
