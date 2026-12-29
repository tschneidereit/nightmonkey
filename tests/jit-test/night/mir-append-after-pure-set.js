// A loop appends to an array or a plain object through the runtime. That gives compiled code
// a cached row for the shape, with which it appends by itself. The row must not let it append
// where the engine wouldn't, or skip a setter for an index on a prototype.

function fill(a) {
  for (var i = 0; i < 40; i++) {
    a[i] = i % 7 == 3 ? "s" + i : i;
  }
  return a;
}
function put(a, i, v) {
  a[i] = v;
  return a[i];
}
function strictPut(a, i, v) {
  "use strict";
  a[i] = v;
}
class List extends Array {}

var makers = [() => [], () => new Array(40), () => new List, () => ({})];
for (var make of makers) {
  for (var r = 0; r < 5; r++) {
    var a = fill(make());
    assertEq([a[3], a[38], a[39]].join(), "s3,s38,39");
    assertEq(put(a, 40, r), r);
    delete a[5];
    assertEq(put(a, 5, r), r);
    assertEq(Object.keys(a).length, 41);
  }
  var refuse = [Object.freeze, Object.preventExtensions];
  if (Array.isArray(a)) {
    assertEq(a.length, 41);
    refuse.push(a => Object.defineProperty(a, "length", { writable: false }));
  }
  for (var f of refuse) {
    var b = f(fill(make())), error = null;
    assertEq(put(b, 40, 1), undefined);
    try {
      strictPut(b, 40, 1);
    } catch (e) {
      error = e;
    }
    assertEq(error instanceof TypeError, true);
    assertEq(Object.keys(b).length, 40);
  }
}

Object.defineProperty(Object.prototype, 40, {
  set(v) { this.seen = v; }, get() { return "proto"; }, configurable: true,
});
for (var make of makers) {
  var a = fill(make());
  assertEq(put(a, 40, 1) + a.seen, "proto1");
}
delete Object.prototype[40];
assertEq(put(fill([]), 40, 3), 3);
