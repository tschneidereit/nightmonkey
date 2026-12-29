// Leaving a loop or a pattern closes the generator that it iterates over. The
// body is only resumed for this if code has to run there.

let log;

function first(iterable) {
  for (let v of iterable) return v;
}
function destructured(iterable) {
  let [v] = iterable;
  return v;
}
let iterable = {
  [Symbol.iterator]() { return this; },
  next() { return { value: 1, done: false }; },
  return() { log.push("closed"); return { done: true }; },
};

function* plain() { yield 1; log.push("resumed"); }
function* inCatch() { try { yield 1; } catch { log.push("caught"); } }
function* inFinally() { try { yield 1; } finally { log.push("finally"); } }
function* afterFinally() { try { log.push("body"); } finally { log.push("finally"); } yield 1; }
function* inForOf() { for (let v of iterable) yield v; }
function* inPattern() { let [a, b = yield 1] = inner(); }
function* inner() { try { yield 0; yield undefined; } finally { log.push("inner"); } }
function* delegating() { yield* iterable; }

let cases = [
  [plain, ""], [inCatch, ""], [inFinally, "finally"], [afterFinally, "body,finally"],
  [inForOf, "closed"], [inPattern, "inner"], [delegating, "closed"],
];

function test() {
  for (let [f, expected] of cases) {
    for (let leave of [first, destructured]) {
      log = [];
      let g = f();
      assertEq(leave(g), 1);
      assertEq(g.next().done, true);
      assertEq(log.join(), expected, f.name);
    }
  }

  // A generator that hasn't started, and one that is running.
  let g = plain();
  let [] = g;
  assertEq(g.next().done, true);
  let error;
  g = (function* () {
    yield 1;
    let self = { next: () => ({ value: 1 }), return: () => g.return() };
    try { first({ [Symbol.iterator]: () => self }); } catch (e) { error = e; }
  })();
  g.next();
  g.next();
  assertEq(error instanceof TypeError, true);

  // An own `return` doesn't close it.
  g = plain();
  g.return = () => ({});
  first(g);
  log = [];
  g.next();
  assertEq(log.join(), "resumed");
}
for (let i = 0; i < 20; i++) test();
