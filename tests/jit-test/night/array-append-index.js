// `a[a.length] = x` appends without a call once the array's shape is known.
// Arrays that can't take a plain append must still refuse it.

function fill(a, n) {
  for (var k = a.length, e = k + n; k < e; k++) a[k] = k;
  return a;
}
function strictFill(a, n) {
  "use strict";
  for (var k = a.length, e = k + n; k < e; k++) a[k] = k;
}
function objects(n) {
  var a = [];
  for (var k = 0; k < n; k++) a[k] = { k };
  return a;
}
function refuses(a) {
  assertEq(fill(a, 2).join(), "0");
  var error;
  try { strictFill(a, 2); } catch (e) { error = e; }
  assertEq(error instanceof TypeError, true);
}

for (var i = 0; i < 20; i++) {
  assertEq(fill([], 5).join(), "0,1,2,3,4");
  assertEq(fill([], 100).length, 100);
  var o = objects(50);
  if (i == 19) minorgc();
  assertEq(o.map(x => x.k).join(), fill([], 50).join());

  refuses(Object.defineProperty([0], "length", { writable: false }));
  refuses(Object.freeze([0]));
  refuses(Object.preventExtensions([0]));
}

// An array whose length isn't writable has room up to its length.
var room = [0];
room.length = 3;
Object.defineProperty(room, "length", { writable: false });
for (var i = 1; i < 4; i++) room[i] = i;
assertEq(room.join(), "0,1,2");

function pastTheEnd() { var a = []; a[0] = 0; a[5] = 5; a[1] = 1; return a.join(); }
for (var i = 0; i < 20; i++) assertEq(pastTheEnd(), "0,1,,,,5");

// Receivers that aren't arrays.
var plain = { length: 0 };
fill(plain, 3);
assertEq(plain[2] + plain.length, 2);
function args() { return fill(arguments, 2); }
assertEq(args("a")[2], 2);

// An indexed setter on the prototype, added after the shape is known.
var set = [];
Object.defineProperty(Array.prototype, 2, { set(v) { set.push(v); }, get() { return "p"; } });
assertEq(fill([], 4).join(), "0,1,p,3");
assertEq(set.join(), "2");
