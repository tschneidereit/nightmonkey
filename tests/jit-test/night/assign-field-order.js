// `Object.assign` in a constructor adds the fields in another order than the constructor's
// own writes. The engine has to report each added property, or compiled reads load the
// fields from the wrong slots. The values come from `JSON.parse`, so that the reads check
// only the slots, not the types.

const vals = JSON.parse('[1, "s", 2.5]');

class Point {
  constructor(opts) {
    if (opts) {
      Object.assign(this, opts);
    } else {
      this.a = vals[0];
      this.b = vals[1];
      this.c = vals[2];
    }
  }
  getA() { return this.a; }
  getB() { return this.b; }
  getC() { return this.c; }
}
function show(p) { return [p.getA(), p.getB(), p.getC(), ...Object.keys(p)].join(); }

const [a, b, c] = vals;
for (let i = 0; i < 40; i++) {
  assertEq(show(new Point(null)), "1,s,2.5,a,b,c");
  assertEq(show(new Point({ c, b, a })), "1,s,2.5,c,b,a");
  assertEq(show(new Point({ x: i, b, a, c })), "1,s,2.5,x,b,a,c");
  assertEq(show(new Point({ c })), ",,2.5,c");
}
