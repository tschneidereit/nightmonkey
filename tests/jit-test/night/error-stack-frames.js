// `Error.stack` and an error's position include compiled frames, with the same positions as in the
// interpreter. The expected stacks have the lines and columns of the code in this file.

// Each frame as "name:line:column", newest first.
function frames(e) {
  const lines = e.stack.split("\n").filter(Boolean);
  return lines.map(l => l.replace(/@.*?:(\d+):(\d+)$/, ":$1:$2")).join(" ");
}
function repeat(f, want) {
  for (let i = 0; i < 3; i++) {
    const e = f();
    assertEq(frames(e).split(" repeat:")[0], want);
    assertEq(want.split(" ")[0].endsWith(`:${e.lineNumber}:${e.columnNumber}`), true);
  }
}

function leaf() { return new Error(); }
function middle(x) { const e = leaf(x + 1); return e; }
repeat(function direct() { return middle(1); }, "leaf:17:26 middle:18:36 direct:19:35");

function getY(o) { return o.x.y; }
repeat(function thrown() { try { getY({}); } catch (e) { return e; } }, "getY:21:20 thrown:22:38");

// Code that isn't compiled, between compiled functions.
const interpreted = eval("(function interpreted(f) { return f(); })");
repeat(function below() { return interpreted(leaf); }, "leaf:17:26 interpreted:1:35 below:26:34");

function* generator() { yield 1; yield new Error(); }
repeat(function resumed() {
  const g = generator();
  g.next();
  return g.next().value;
}, "generator:28:40 resumed:32:12");

// The locals of a function that reads its actuals are at an offset that depends on their number,
// which can be larger than what fits into the caller's site word.
function usesArguments(a) { return arguments.length > 1 ? new Error() : null; }
// This keeps the call from being inlined.
const targets = [leaf, usesArguments];
function forwards() { return targets[this.k].apply(this, arguments); }
for (const count of [2, 20000]) {
  const o = { k: 1, forwards }, actuals = new Array(count).fill(0);
  repeat(function forwarded() { return o.forwards(...actuals); },
         "usesArguments:37:59 forwards:40:46 forwarded:43:42");
}
// The caller inlines `forwards` and copies a known number of actuals.
const known = { k: 1, forwards };
repeat(function inlined() { return known.forwards(1, 2, 3); },
       "usesArguments:37:59 forwards:40:46 inlined:48:42");

// An exception calls the `return` method. The call that threw is no longer on the stack.
let closed;
const iterable = {
  [Symbol.iterator]() { return this; },
  next() { return { done: false }; },
  return() { closed = new Error(); return {}; },
};
function thrower() { throw 1; }
repeat(function closes() {
  try {
    [closed[thrower(1, 2, 3)]] = iterable;
  } catch (e) {}
  return closed;
}, "return:56:23 closes:61:13");

// The file name of evaluated code has the position of the caller that created it.
function viaFunction() { return new Function("return new Error().stack")(); }
assertEq(/ line 67 > Function:3:8/.test(viaFunction().split("\n")[0]), true);
