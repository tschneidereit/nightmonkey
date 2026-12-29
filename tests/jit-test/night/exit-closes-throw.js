// `return`, `break` and `continue` first leave the blocks around them and then
// close the iterators of the loops they leave. If closing one throws, the handler
// must run in its own environment.

let iterable = {
  [Symbol.iterator]() { return this; },
  next() { return { value: 1, done: false }; },
  return() { throw new RangeError("closing"); },
};
// Closures over the variables of a block make it have an environment.
let keep = f => {};

function leave(exit) {
  let v = 5;
  keep(() => v);
  try {
    outer: for (;;) {
      let u = 1;
      keep(() => u);
      for (let x of iterable) {
        keep(() => x);
        if (exit == "return") return x;
        if (exit == "break") break;
        continue outer;
      }
    }
  } catch (e) {
    let w = v;
    keep(() => w);
    return e.message + w + v;
  }
}

function leaveWith() {
  let v = 5;
  try {
    with ({ a: 1 }) {
      for (var x of iterable) return a;
    }
  } catch (e) {
    return e.message + v + typeof a;
  }
}

// The return reads `this` after the blocks are left.
class Derived extends Object {
  constructor() {
    super();
    keep(() => this);
    for (let x of [1, 2]) {
      keep(() => x);
      this.x = x;
      return;
    }
  }
}

for (let i = 0; i < 20; i++) {
  for (let exit of ["return", "break", "continue"]) assertEq(leave(exit), "closing55");
  assertEq(leaveWith(), "closing5undefined");
  assertEq(new Derived().x, 1);
}
