// An own `length` property on a typed array shadows the builtin getter.

function ofData(a) { a[0] = 1; return a.length; }
function ofAccessor(a) { a[0] = 1; return a.length; }
function ofPlain(a) { a[0] = 1; return a.length; }

var data = Object.defineProperty(new Int32Array(2), "length", { value: 40 });
var accessor = Object.defineProperty(new Int8Array(2), "length", { get() { return 7; } });
for (var i = 0; i < 10; i++) {
  assertEq(ofData(data), 40);
  assertEq(ofAccessor(accessor), 7);
  assertEq(ofPlain(new Int32Array(3)), 3);
}
