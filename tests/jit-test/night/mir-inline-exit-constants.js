// An inlined constructor can finish in baseline, and what follows starts a loop
// at 0. All exits of an inlined frame go on from one block, so the constant has
// to be made after it.
function Acc() { this.total = 0; this.n = 0; }
function make() {
  const o = new Acc();
  function run(a) {
    let s = 0;
    for (let i = 0; i < a.length; i++) {
      o.total = o.total + 1;
      s = a[i] * 2 + s;
    }
    return s;
  }
  return { run, get: () => o.total };
}
function total() {
  const m = make();
  for (let k = 0; k < 30; k++) {
    m.run([1, 2, "6", 7]);
  }
  return m.get();
}
assertEq(total(), 120);

// Two inlined closures of one script. A boxed constant on such an edge is fine.
function mk(n) { return function () { return n; }; }
function P() {}
P.prototype.a = mk(1);
P.prototype.b = mk(2);
function sum(p, n) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    s = s * 3 % 1000 + p.a() * 10 + p.b();
  }
  return s;
}
for (let k = 0; k < 20; k++) {
  assertEq(sum(new P(), 5), 452);
}
