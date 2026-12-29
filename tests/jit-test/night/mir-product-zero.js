// A product of int32s that is -0 leaves optimized code. That check must also
// run if the only uses of the product were folded because of its range.

var sink;
function constant() { let v = 0; return -v - v; }
function masked(x) { let v = x & 0; return -v - v; }
function sum(x) { let v = x & 0; let n = v * -5; return n + n; }
function product(x) { let v = x & 0; let n = -v; return n * 3; }
function timesZero(x) { let v = (x & 3) - 3; return -v * 0; }
function otherUse(x) {
  let v = x & 0;
  let n = -v;
  sink = n | 0;
  return n - v;
}
function choice(x, y) {
  let v = x & 0;
  let n = -v;
  return y ? n - v : n - 1;
}
// This has no use that could tell 0 from -0.
function truncated(x) { let v = (x & 15) - 8; return (v * -3) | 0; }

for (var i = 0; i < 20; i++) {
  assertEq(constant(), -0);
  assertEq(masked(i), -0);
  assertEq(sum(i), -0);
  assertEq(product(i), -0);
  assertEq(timesZero(i), (i & 3) == 3 ? -0 : 0);
  assertEq(otherUse(i), -0);
  assertEq(sink, 0);
  assertEq(choice(i, i & 1), i & 1 ? -0 : -1);
  assertEq(truncated(i), 24 - 3 * (i & 15));
}
