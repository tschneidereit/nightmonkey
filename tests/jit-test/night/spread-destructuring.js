// Spreads and patterns of an unmodified packed array don't create an iterator.
// Check them, and the arrays and iterables that need one.

const log = [];
// An iterable that records how it's used.
function traced(n) {
  let i = 0;
  return {
    [Symbol.iterator]() { return this; },
    next() { log.push("next"); return { value: i, done: i++ >= n }; },
    return() { log.push("return"); return {}; },
  };
}
function uses(f, n) {
  log.length = 0;
  f(traced(n));
  return log.join();
}

function spread(a) { return [...a]; }
function defaults([a = "A", b = "B"]) { return a + "," + b; }
function rest([a, ...r]) { return a + ":" + r.join(); }

function test() {
  const array = [1, 2];
  const copy = spread(array);
  copy.push(3);
  assertEq(array.join() + "|" + copy.join(), "1,2|1,2,3");
  assertEq(defaults([]) + "|" + defaults([undefined, 2, 3]), "A,B|A,2");
  assertEq(rest([1, 2, 3]) + "|" + rest([]), "1:2,3|undefined:");

  // Holes, also at the end.
  assertEq(1 in spread([1, , 3]), true);
  const long = [1];
  long.length = 2;
  assertEq(defaults(long) + rest(long), "1,B1:");
  const own = [1, 2];
  own[Symbol.iterator] = function* () { yield "own"; };
  assertEq(spread(own) + defaults(own) + rest(own), "ownown,Bown:");
  assertEq(spread(new Set([1, 2])) + defaults("ab") + rest(new Set([1, 2])), "1,2a,b1:2");
  assertEq(uses(defaults, 5), "next,next,return");
  assertEq(uses(defaults, 1), "next,next");
  assertEq(uses(rest, 1), "next,next");
  assertEq(uses(spread, 1), "next,next");

  // The array changes while it's destructured.
  const shrinking = [undefined, 2, 3];
  const [a = (shrinking.length = 1, "a"), b = "b"] = shrinking;
  assertEq(a + b, "ab");
}
for (let i = 0; i < 40; i++) test();

Array.prototype[0] = "proto";
assertEq(defaults([, 2]) + spread([, 2]), "proto,2proto,2");
delete Array.prototype[0];
const proto = Object.getPrototypeOf([].values());
const { next } = proto;
let calls = 0;
proto.next = function () { calls++; return next.call(this); };
spread([1, 2]);
defaults([1]);
assertEq(calls, 5);
proto.next = next;
Array.prototype[Symbol.iterator] = function* () { yield "patched"; };
assertEq(spread([1, 2]) + defaults([1]), "patchedpatched,B");
