// Later accesses to a receiver reuse the outcome of an earlier access's test of its layout. The
// outcome must not be used after code that may have changed the receiver. A receiver that failed
// the test must take the generic path each time.

function Point(p, mass) { this.p = p; this.mass = mass; this.sum = 0; }
// The same names in another order.
function Other(p, mass) { this.mass = mass; this.sum = 0; this.p = p; }

// `change` may do anything to `o` between the accesses.
function between(o, change) {
  const a = o.p, b = o.mass;
  o.sum = 1;
  change(o);
  const c = o.p;
  o.sum = 2;
  return [a, b, c, o.mass, o.sum].join();
}
const changes = [
  [o => {}, "3,7,3,7,2"],
  [o => { o.p = "s"; }, "3,7,s,7,2"],
  [o => { delete o.p; }, "3,7,,7,2"],
  [o => { Object.freeze(o); }, "3,7,3,7,1"],
];

// Another access changes the receiver through an alias.
function viaSet(o, other, v) {
  const p = o.p;
  other.p = v;
  return [p, o.p, o.mass].join();
}
function viaGet(o, other) {
  const p = o.p, q = other.q;
  return [p, q, o.p, o.mass].join();
}

// The inline cache gives a value of another type than the layout has.
function sum(o) {
  const p = o.p, mass = o.mass;
  return p + mass;
}

function run() {
  for (let n = 0; n < 20; n++) {
    for (const [change, want] of changes) {
      assertEq(between(new Point(3, 7), change), want);
      assertEq(between(new Other(3, 7), change), want);
    }
    const o = new Point(1, 3);
    assertEq(viaSet(o, new Point(0, 0), n), "1,1,3");
    assertEq(viaSet(o, o, "t"), "1,t,3");
    assertEq(viaGet(new Point(1, 3), { q: 9 }), "1,9,1,3");
    const p = new Point(1, 3);
    assertEq(viaGet(p, { get q() { delete p.p; p.mass = "m"; return 9; } }), "1,9,,m");
    assertEq(sum(new Point(n, 1)), n + 1);
    assertEq(sum({ mass: "b", p: 1.5 }), "1.5b");
  }
}
run();
