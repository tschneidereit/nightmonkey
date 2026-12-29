// A function that replaces a global function reads it again afterwards. The
// check before the store must not be used for the read after it: the function
// would fall back to baseline, which `--strict-coverage` reports.

function f1(x) { return x; }
function f2(x) { return x; }

function readAfter() {
  var old = f1;
  f1 = x => x + 1;
  return [old, f1];
}
function callAfter() {
  var old = f2;
  f2 = x => x + 2;
  var r = f2(1);
  f2 = old;
  return r * 10 + f2(1);
}

for (let i = 0; i < 20; i++) {
  let [old, now] = readAfter();
  assertEq(old(i), i + (i > 0));
  assertEq(now(i), i + 1);
  assertEq(f1(i), i + 1);
  assertEq(callAfter(), 31);
}
