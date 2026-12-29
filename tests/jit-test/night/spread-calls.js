// Calls with a spread array copy its elements to the frame of a compiled callee
// without a helper.

function repeat(f, n = 60) {
  for (let i = 0; i < n; i++) f(i);
}
function call(f, a) { return f(...a); }
function method(o, a) { return o.m(...a); }

const three = (a, b, c) => `${a},${b},${c}`;
function last() { return arguments.length + ":" + arguments[arguments.length - 1]; }
const o = { m(a, b) { return this === o ? a + b : "wrong this"; } };
repeat(i => {
  assertEq(call(three, []), "undefined,undefined,undefined");
  assertEq(call(three, [i, "b", 1.5, 4]), `${i},b,1.5`);
  assertEq(method(o, [i, 1]), i + 1);
});

// The largest count that a site word can hold, and one more.
repeat(i => {
  for (const n of [16383, 16384]) {
    const a = new Array(n).fill(1);
    a[n - 1] = i;
    assertEq(call(last, a), n + ":" + i);
  }
}, 5);

// The callee gets the elements from before the call, and they are traced.
repeat(i => {
  const a = [i, 2, 3];
  assertEq(call((x, y, z) => { a.length = 0; a.push(9, 9, 9, 9, 9); return x + y + z; }, a), i + 5);
  assertEq(call((x, y) => { gc(); return x.v + y.v; }, [{ v: i }, { v: 1 }]), i + 1);
}, 20);

// Callees without a compiled body, and values that aren't functions.
class K {}
function fails(f, a) { try { call(f, a); } catch (e) { return e.constructor.name; } return "no error"; }
repeat(i => {
  assertEq(call(Math.max, [1, i, 3]), Math.max(i, 3));
  assertEq(call(three.bind(null, "bound"), [i, 2]), `bound,${i},2`);
  for (const f of [K, undefined, {}]) assertEq(fails(f, [1]), "TypeError");
  assertEq(fails(() => { throw new RangeError(); }, [1, 2]), "RangeError");
});

// Recursion ends with an error and not a trap.
function deep(n, ...r) { return deep(...[n + 1, ...r]); }
let error;
try { deep(0, 1, 2, 3); } catch (e) { error = e; }
assertEq(error !== undefined, true);

// Holes and other iterables.
repeat(i => {
  assertEq(call(three, [i, , 3]), `${i},undefined,3`);
  assertEq(call(three, new Set([i, "x"])), `${i},x,undefined`);
});
Array.prototype[Symbol.iterator] = function* () { yield "patched"; };
repeat(i => assertEq(call(three, [i, 2]), "patched,undefined,undefined"));
