// Iterators whose `next` function is bound to them, as in the `for-of` loops that
// Babel transpiles.
function loose(iterable) {
  var it = iterable[Symbol.iterator]();
  return it.next.bind(it);
}
function collect(iterable) {
  var out = [];
  for (var next = loose(iterable), step; !(step = next()).done;) out.push(step.value);
  assertEq(step.value, undefined);
  assertEq(next().done, true);
  return JSON.stringify(out);
}
function thrown(f) {
  try { f(); } catch (e) { return e.constructor; }
}

for (var i = 0; i < 40; i++) {
  assertEq(collect([1, "a", , 2.5]), '[1,"a",null,2.5]');
  assertEq(collect(new Map([["k", 1]])), '[["k",1]]');
  assertEq(collect(new Set([3, 4])), "[3,4]");
  assertEq(collect("ab"), '["a","b"]');
  assertEq(collect((function* () { yield 1; yield 2; })()), "[1,2]");
}

// What a getter on an element throws reaches the caller.
var a = [0, 1];
Object.defineProperty(a, 1, { get() { throw new RangeError(); } });
var next = loose(a);
assertEq(next().value, 0);
assertEq(thrown(next), RangeError);

// Bound to something else, with bound arguments, and called as a constructor.
var it = [1, 2][Symbol.iterator]();
for (var bad of [{}, null, [], new Map().entries()]) {
  assertEq(thrown(it.next.bind(bad)), TypeError);
}
assertEq(it.next.bind(it, "x")().value, 1);
var bound = it.next.bind(it);
assertEq(thrown(() => new bound()), TypeError);
assertEq(it.next().value, 2);

// Another function in place of `next`.
var proto = Object.getPrototypeOf(it), original = proto.next, calls = 0;
proto.next = function () { calls++; return original.call(this); };
assertEq(collect([1, 2]), "[1,2]");
assertEq(calls, 4);
