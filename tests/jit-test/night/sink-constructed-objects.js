// If a constructor has no observable effect before its last field, the object is made with all
// its fields when it is complete. If that isn't possible, the whole `new` runs in baseline, so
// nothing may happen twice. `Reflect` hides the last calls of each case from the analysis.

function show(o) { return Object.entries(o).join(";"); }

// An exit after the first field.
function Quotient(a, b) { this.p = a * b; this.q = a / b; }
function quotient(a, b) { return new Quotient(a, b); }
for (let i = 0; i < 20; i++) assertEq(show(quotient(i, 2)), `p,${2 * i};q,${i / 2}`);
let calls = 0;
const operand = { valueOf() { calls++; return 3; } };
assertEq(show(Reflect.apply(quotient, null, [operand, 2])), "p,6;q,1.5");
assertEq(calls, 2);

// The constructor reads a property of its unfinished object from the prototype.
function Point() { this.initialize.apply(this, arguments); }
Point.prototype.initialize = function (x, y) { this.x = x; this.y = y; };
function point(x, y) { return new Point(x, y); }
for (let i = 0; i < 20; i++) assertEq(show(point(i, "s")), `x,${i};y,s`);
let gets = 0;
const { initialize } = Point.prototype;
const getter = { get() { gets++; return initialize; } };
Reflect.apply(Object.defineProperty, null, [Point.prototype, "initialize", getter]);
assertEq(show(point(1, 2)), "x,1;y,2");
assertEq(gets, 1);

// A constructor that can return before its last field isn't changed.
function Early(a) {
  this.a = a;
  if (a < 0) return;
  this.b = a + 0.5;
}
function early(a) { return new Early(a); }
for (let i = 0; i < 20; i++) assertEq(show(early(i)), `a,${i};b,${i + 0.5}`);
assertEq(show(early(-1)), "a,-1");
