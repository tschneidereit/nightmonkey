// A generator resumes with `this` guarded to its predicted layout. The arm that
// raises a `throw()` or a `return()` weakens that guard's value, and the arm
// that goes on must not use the weakened one, or the generator falls back to
// baseline, which `--strict-coverage` reports.

class Range {
  constructor(n) { this.n = n; this.done = 0; }
  *items() {
    for (var i = 0; i < this.n; i++) yield i + this.done;
    this.done++;
    return this;
  }
  *guarded() {
    try { yield this.n; } catch (e) { yield e + this.n; } finally { this.done += 10; }
  }
}

for (let i = 0; i < 40; i++) {
  let r = new Range(3);
  assertEq([...r.items(), ...r.items()].join(), "0,1,2,1,2,3");
  assertEq(r.done, 2);

  let g = r.guarded();
  assertEq(g.next().value, 3);
  assertEq(g.throw(i).value, i + 3);
  assertEq(g.next().done, true);
  assertEq(r.done, 12);

  g = r.guarded();
  g.next();
  assertEq(g.return(i).value, i);
  assertEq(r.done, 22);
}

// `this` gets another layout while the generator is suspended.
for (let i = 0; i < 20; i++) {
  let r = new Range(2), g = r.items();
  assertEq(g.next().value, 0);
  r.extra = i;
  delete r.done;
  r.done = 5;
  assertEq(g.next().value, 6);
  assertEq(g.next().value, r);
  assertEq(r.done, 6);
}
