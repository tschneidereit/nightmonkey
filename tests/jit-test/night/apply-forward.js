// `f.apply(this, arguments)` in a function that uses `arguments` only for such
// calls copies the actuals to the frame of `f`, if `f` is compiled and isn't
// inlined.

// Calls through `target` aren't inlined.
var target;
function forward() { return target.apply(this, arguments); }

function show(a, b) { return [this.name, a, b, arguments.length].join(); }
function last() { return arguments.length + ":" + arguments[arguments.length - 1]; }
function describe(a) { return JSON.stringify(a) + arguments.length; }
function collects(a, b) { minorgc(); return { v: a.v + b.v }; }

// An object literal escapes if it's passed to an inlined function that forwards it.
function literal(x) { var o = { a: x }; return forward(o, 1) + o.a; }
// The values of the caller are traced and reloaded if the callee collects.
function twice() {
  var before = { v: 1 };
  var x = target.apply(this, arguments);
  var y = target.apply(this, arguments);
  return x.v + y.v + before.v;
}

var recv = { name: "r", forward };
for (var i = 0; i < 40; i++) {
  target = show;
  assertEq(recv.forward(), "r,,,0");
  assertEq(recv.forward(i, 1, 2), `r,${i},1,3`);
  target = describe;
  assertEq(literal(i), `{"a":${i}}2${i}`);
  target = collects;
  assertEq(twice({ v: i }, { v: 2 }), 2 * (i + 2) + 1);
}

// The largest number of actuals that a site word can hold, and one more.
target = last;
for (var n of [16383, 16384]) {
  var many = new Array(n).fill(1);
  many[n - 1] = "last";
  assertEq(forward(...many), n + ":last");
}

// Targets that aren't compiled functions, and running out of stack.
function thrown() { try { target.apply(this, arguments); } catch (e) { return e.constructor; } }
function recurses() { return target.apply(this, arguments); }
class C {}
for (var i = 0; i < 5; i++) {
  target = Math.max;
  assertEq(forward(2, 3), 3);
  target = { apply(t, a) { return "own" + a.length; } };
  assertEq(forward(2, 3), "own2");
  target = C;
  assertEq(thrown(1), TypeError);
  target = recurses;
  assertEq(thrown(1), InternalError);
}
