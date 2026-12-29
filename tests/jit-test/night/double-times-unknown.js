// Arithmetic with one operand that is a double and another whose type isn't
// predicted: a number, or anything that converts to one.

function P(x) { this.x = x + 0.5; }
function all(p, w) { return [p.x * w, w - p.x, p.x / w].join(); }
var calls = 0;
var p = new P(1);
for (var i = 0; i < 60; i++) {
  assertEq(all(p, 2), "3,0.5,0.75");
  assertEq(all(p, 0.25), "0.375,-1.25,6");
  assertEq(all(p, -0), "0,-1.5,-Infinity");
  assertEq(all(p, undefined), "NaN,NaN,NaN");
  assertEq(all(p, "3"), "4.5,1.5,0.5");
  assertEq(all(p, { valueOf() { calls++; return 4; } }), "6,2.5,0.375");
}
assertEq(calls, 180);
for (var f of [w => p.x * w, w => w - p.x, w => p.x / w]) {
  var error = null;
  try { f(1n); } catch (e) { error = e; }
  assertEq(error instanceof TypeError, true);
}
