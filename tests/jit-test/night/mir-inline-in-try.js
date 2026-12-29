// Calls are inlined in `try` blocks and in the bodies of `for-of` loops. An exception from an
// inlined callee must reach the handler with the caller's state from before the call.

function check(x) {
  if (x < 0) {
    throw new RangeError("neg" + x);
  }
  return x * 2;
}
function deep(x) { return check(x) + 1; }

function tryCatch(a) {
  let s = 0, last = -1;
  const log = [];
  for (let i = 0; i < a.length; i++) {
    try {
      last = i;
      s = s + deep(a[i]);
      last = -1;
    } catch (e) {
      log.push(e.message + "@" + i + ":" + last + ":" + s);
    }
  }
  return s + " " + log.join();
}

// Each iteration has its own environment, and an exception closes the iterator.
let closed = 0;
const countdown = {
  [Symbol.iterator]() { this.n = 2; return this; },
  next() { return { value: this.n--, done: false }; },
  return() { closed++; return {}; },
};
function closing(iterable) {
  const r = [];
  try {
    for (const x of iterable) {
      const y = check(x);
      r.push(() => x + y);
    }
  } catch (e) {
    r.push(() => e.message);
  }
  return r.map(f => f()).join();
}

function id(x) { return x; }
function mixed(f, x) {
  try {
    return f(x) + 1;
  } catch (e) {}
}

for (let i = 0; i < 20; i++) {
  assertEq(tryCatch([1, -2, 3]), "10 neg-2@1:1:3");
  assertEq(closing(countdown), "6,3,0,neg-1");
  assertEq(closed, i + 1);
  assertEq(mixed(id, 1), 2);
}
// A result of another type leaves optimized code in the `try` block.
assertEq(mixed(id, "a"), "a1");
