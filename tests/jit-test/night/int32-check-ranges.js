// An int32 overflow check also proves a range: a sum or product of non-negative
// int32s that passed it is not negative. Code that relies on the range must
// not lose the check, even if only ToInt32 sees the result.

function shiftProduct(x, y) { return ((x & 0x7fffffff) * (y & 0x7fffffff)) >> 31; }
function shiftSum(x, y) { return ((x & 0x7fffffff) + (y & 0x7fffffff)) >> 31; }
function maskThenSubtract(x, y, z) {
  var t = (x & 0xffff) * (y & 0xffff);
  return (t & z) - 5;
}
function sameTwice(x, y) {
  var t = (x & 0xffff) * (y & 0xffff);
  return (t | 0) + (t < 0 ? 1 : 0);
}
function shiftInLoop(n) {
  var c = 0;
  for (var i = 0; i < n; i++) c += ((i & 0xffff) * 0xffff) >> 31;
  return c;
}

for (var i = 0; i < 200; i++) {
  assertEq(shiftProduct(i, 3), 0);
  assertEq(shiftSum(i, 3), 0);
  assertEq(maskThenSubtract(i, 3, -1), 3 * i - 5);
  assertEq(sameTwice(i, 3), 3 * i);
}
assertEq(shiftProduct(0x40000000, 2), -1);
assertEq(shiftSum(0x7fffffff, 1), -1);
assertEq(maskThenSubtract(0xffff, 0xffff, -1), -131076);
assertEq(maskThenSubtract(0xffff, 0xffff, -2147483648), -2147483653);
assertEq(sameTwice(0xffff, 0xffff), -131071);
assertEq(shiftInLoop(1000), 0);
assertEq(shiftInLoop(65536), -32767);
