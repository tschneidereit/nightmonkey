// An object literal passed to an inlined function that reads its actuals from
// its frame: through `arguments`, a forward of them, or a self-hosted function's
// `ArgumentsLength` and `GetArgument`.

function C(o) { this.v = o.k; }
function Wrapper() { C.apply(this, arguments); }
function forwarded(i) { return new Wrapper({ k: i }).v; }

function first() { return arguments[0].k + arguments.length; }
function viaArguments(i) { return first({ k: i }, { k: "unused" }); }
function second(a) { return arguments[1].k + a; }
function extra(v) { return second(v, { k: 1 }); }
function rest(...r) { return r[0].k + r.length; }
function viaRest(i) { return rest({ k: i }); }
function thisArg(a, k) { return a.map(function (x) { return this.k + x; }, { k }).join(); }
function initial(a, k) { return a.reduce((o, x) => { o.sum += x; return o; }, { sum: k }).sum; }

// The object is used after the call too, so it's the same object.
function identity(a) {
  var o = { n: 0 };
  a.forEach(function () { this.n++; }, o);
  return o.n;
}

for (var i = 0; i < 20; i++) {
  assertEq(forwarded(i), i);
  assertEq(viaArguments(i), i + 2);
  assertEq(extra(i), i + 1);
  assertEq(viaRest(i), i + 1);
  assertEq(thisArg([1, 2], i), (i + 1) + "," + (i + 2));
  assertEq(initial([1, 2], i), i + 3);
  assertEq(identity([1, 2, 3]), 3);
}
// These leave optimized code in the callee, which then reads the actuals.
assertEq(extra(JSON.parse('"s"')), "1s");
assertEq(thisArg(JSON.parse('["a"]'), 1), "1a");
