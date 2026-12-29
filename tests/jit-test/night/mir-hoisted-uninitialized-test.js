// The first use of a `let` in a loop checks that it is initialized, and later
// uses don't. Compiled code tests an invariant value before the loop, where the
// check hasn't run. That test must not crash, even if the loop has no iterations
// or its check then throws.

function id(x) { return x; }
function truth(items, k) {
  switch (k) {
    case 0: let v = "s";
    case 1: for (let q of items) { id(v); id(v || 5); }
  }
  return "end";
}
function type(items, k) {
  switch (k) {
    case 0: let v = "s";
    case 1: for (let q of items) { id(v); id(typeof v); }
  }
  return "end";
}
function typeIs(items, k) {
  switch (k) {
    case 0: let v = "s";
    case 1: for (let q of items) { id(v); id(typeof v == "string" ? 1 : 2); }
  }
  return "end";
}
function isNull(items, k) {
  switch (k) {
    case 0: let v = "s";
    case 1: for (let q of items) { id(v); id(v === null ? 1 : 2); }
  }
  return "end";
}

for (let f of [truth, type, typeIs, isNull]) {
  for (let i = 0; i < 40; i++) {
    assertEq(f([1, 2], 0), "end");
    assertEq(f([], 1), "end");
    let error;
    try {
      f([1], 1);
    } catch (e) {
      error = e;
    }
    assertEq(error instanceof ReferenceError, true);
  }
}
