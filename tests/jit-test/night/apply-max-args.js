// A call with the maximum number of arguments doesn't fit on the AOT value
// stack. The interpreter must run it.

var n = getMaxArgs();
function f() { return arguments.length + "," + arguments[arguments.length - 1]; }

var array = new Array(n).fill(1);
array[n - 1] = "last";
assertEq(f.apply(null, array), n + ",last");

// Unbounded recursion still throws.
function r(k) { return r(k + 1) + 1; }
var error = null;
try { r(0); } catch (e) { error = e; }
assertEq(error instanceof InternalError, true);

// A generator may throw instead of running, but must not change tiers between
// its creation and a resume.
function* gen() { var a = yield arguments.length; return a; }
try {
  var it = gen.apply(null, array);
  assertEq(it.next().value, n);
  assertEq(it.next(7).value, 7);
} catch (e) {
  assertEq(e instanceof InternalError, true);
}
