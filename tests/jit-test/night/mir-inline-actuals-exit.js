// An inlined callback that reads its arguments only through `arguments` leaves
// optimized code where its first formal hasn't the predicted type. The frame it
// continues with has all its arguments.

function strict(a) {
  return a.map(function (x, i) { "use strict"; return arguments[0] + ":" + arguments.length; }).join();
}
function asObject(a) {
  return a.map(function (x) { "use strict"; return Array.from(arguments)[0]; }).join();
}
function sloppy(a) { return a.map(function (x) { return arguments[0]; }).join(); }
function rest(a) { return a.map(function (...r) { return r[0]; }).join(); }
function restAfter(a) { return a.map(function (x, ...r) { return r[0]; }).join(); }
function later(a) {
  return a.map(function (x, i) { "use strict"; var y = i + 1; return y + ":" + arguments[0]; }).join();
}
function direct(v) { return (function (x) { "use strict"; return arguments[0]; })(v); }

function check(a, x) {
  assertEq(strict(a), x + ":3,1:3");
  assertEq(asObject(a), x + ",1");
  assertEq(sloppy(a), x + ",1");
  assertEq(rest(a), x + ",1");
  assertEq(restAfter(a), "0,1");
  assertEq(later(a), "1:" + x + ",2:1");
  assertEq(direct(a[0]), a[0]);
}
for (var i = 0; i < 20; i++) {
  check([i, 1], i);
}
// The analysis doesn't see the types of these values.
for (var a of JSON.parse('[[0.5, 1], ["x", 1], [[7], 1]]')) {
  check(a, String(a[0]));
}
