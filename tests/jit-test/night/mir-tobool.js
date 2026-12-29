// ToBoolean is compiled to one range check for int32, boolean, undefined and null, and to tests for
// strings and objects. Types that an earlier test excludes have none.

const values = [
  [0, false], [-1, true], [true, true], [null, false], [undefined, false], ["", false], ["0", true],
  [{}, true], [0.5, true], [NaN, false], [0n, false], [Symbol(), true],
];

function branch(x) { return x ? 1 : 0; }
function value(x) { return !!x; }
function numberOrString(x) {
  if (typeof x == "number" || typeof x == "string") {
    return x ? 1 : 0;
  }
  return 2;
}
// The store's guard proves that the object is native.
function native(x) {
  x[0] = 1;
  return !!x;
}

function checkAll() {
  for (const [x, want] of values) {
    assertEq(branch(x), want ? 1 : 0);
    assertEq(value(x), want);
    const isTested = typeof x == "number" || typeof x == "string";
    assertEq(numberOrString(x), isTested ? Number(want) : 2);
  }
  assertEq(native([]), true);
}
for (let n = 0; n < 10; n++) {
  checkAll();
}

// An object that emulates undefined is false, and the others stay true. It is only created here,
// because objects are tested differently once there is one.
const all = createIsHTMLDDA();
for (let n = 0; n < 10; n++) {
  assertEq(branch(all), 0);
  assertEq(value(all), false);
  assertEq(native(all), false);
  checkAll();
}
