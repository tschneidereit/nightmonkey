// The constructor of `Middle` isn't inlined because of its `finally`. Its `super` call finds out
// from `new.target` for which class to make an object, and compares only four subclasses.
// `Later` is evaluated after the snapshot, and has a layout with six fields all the same.
// mir: construct [^\n]* 4, \d+ ->
// mir: construct [^\n]* 4294967295, 0 ->
// mir: construct [^\n]* 6, \d+ ->

function same(got, want) {
  if (got !== want) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

class Base { constructor(s) { this.strength = s; } }
let last = null;
class Middle extends Base {
  constructor(v, s) {
    super(s);
    this.output = v;
    try { this.done = false; } finally { last = this; }
  }
  run() { this.done = this.output > this.strength; return this.done; }
}
class A extends Middle {}
class B extends Middle {}
class C extends Middle {}
class D extends B { y = 0.5; }
const own = "strength,output,done";

function check(o, C, keys) {
  same(last, o);
  same(Object.getPrototypeOf(o), C.prototype);
  same(Object.keys(o).join(), keys);
  same(o.run(), o.strength < 10);
}
function main() {
  class Later extends B { p = 1; q = 2; r = 3; }
  for (let i = 0; i < 20; i++) {
    check(new A(10, i), A, own);
    check(new B(10, i), B, own);
    check(new C(10, i), C, own);
    check(new D(10, i), D, own + ",y");
    check(new Later(10, i), Later, own + ",p,q,r");
    check(Reflect.construct(A, [10, i], B), B, own);
  }
  Object.setPrototypeOf(Middle, class { constructor(s) { this.other = s; } });
  for (let i = 0; i < 20; i++) check(new D(10, i), D, "other,output,done,y");
}
