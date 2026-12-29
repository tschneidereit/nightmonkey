// `new` of a class is inlined. Check that a call of the class still throws, also if the callee is
// known, and that an inlined constructor takes the prototype of the class it was called for.

class Point {
  constructor(x) { this.x = x; }
  get() { return this.x; }
}
function callAfterNew(C) {
  new C(1);
  C(1);
}
function call() { return Point(1); }
function forward() { return Point.apply(this, arguments); }
function invoke(f) { return f(1); }
function pass() { return invoke(Point); }
function make(i) { return new Point(i); }

for (let i = 0; i < 30; i++) {
  assertEq(make(i).get(), i);
  for (const f of [callAfterNew, call, forward, pass]) {
    let error;
    try { f(Point); } catch (e) { error = e; }
    assertEq(error instanceof TypeError, true, f.name);
  }
}

// The binding gets another class with the same constructor code, and then an arrow function.
function makeClass(tag) {
  return class { constructor(a) { this.a = a; } tag() { return tag; } };
}
let Current = makeClass("first");
function makeCurrent(i) { return new Current(i); }
for (let i = 0; i < 30; i++) assertEq(makeCurrent(i).tag(), "first");
Current = makeClass("second");
for (let i = 0; i < 30; i++) assertEq(makeCurrent(i).tag(), "second");
Current = () => 1;
let error;
try { makeCurrent(1); } catch (e) { error = e; }
assertEq(error instanceof TypeError, true);

class List {
  constructor(n) { this.next = n ? new List(n - 1) : null; }
}
try { new List(1e7); } catch (e) { error = e; }
assertEq(error instanceof InternalError, true);
