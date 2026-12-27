// Strict equality with a value that is `null` on one path and `undefined` on
// another must tell the two apart.

function eq(x, b) { var k = b ? null : undefined; return x === k; }
function ne(x, b) { var k = b ? null : undefined; return x !== k; }
function branch(x, b) {
  var k = b ? null : undefined;
  if (x === k) {
    return 1;
  }
  return 0;
}

for (var f of [eq, (x, b) => !ne(x, b), (x, b) => branch(x, b) == 1]) {
  for (var i = 0; i < 10; i++) {
    assertEq(f(null, false), false);
    assertEq(f(undefined, true), false);
    assertEq(f(null, true), true);
    assertEq(f(undefined, false), true);
  }
}
