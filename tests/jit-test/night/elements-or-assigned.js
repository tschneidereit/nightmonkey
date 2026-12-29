// `a[i] |= x` reads an element that is missing the first time. That gives 0
// without leaving the compiled code, unless something else is there.

function or(a, i, x) { return a[i] |= x; }
function nested(a, i, b) { return a[i] |= b[i] |= 4; }
function selected(a, i, x) { return a[i] |= x > 2 ? x : a[i]; }

for (var k = 0; k < 40; k++) {
  assertEq(or([], 0, 5), 5);
  assertEq(or([, 1], 0, 5), 5);
  assertEq(or([1, 2], 1, 5), 7);
  assertEq(or([2 ** 32 + 8.5], 0, 2), 10);
  var a = [], b = [];
  assertEq(nested(a, 0, b), 4);
  assertEq(a[0] + b[0], 8);
  assertEq(selected([], 0, 1), 0);
  assertEq(selected([], 0, 3), 3);
}

// Values that are converted, and other receivers.
assertEq(or(["12"], 0, 3), 15);
assertEq(or([1n], 0, 2n), 3n);
assertEq(or(new Uint8Array(2), 1, 257), 257);
assertEq(or(new Uint8Array(2), 5, 7), 7);

// Missing elements that a prototype has.
Array.prototype[1] = 64;
assertEq(or([], 1, 1), 65);
delete Array.prototype[1];
var log = "";
Object.defineProperty(Array.prototype, 2, {
  get() { log += "g"; return 16; },
  set(v) { log += "s" + v; },
  configurable: true,
});
assertEq(or([], 2, 1), 17);
assertEq(log, "gs17");
delete Array.prototype[2];
assertEq(or([], 2, 1), 1);
