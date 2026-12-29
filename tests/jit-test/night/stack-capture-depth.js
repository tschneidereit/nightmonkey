// The runtime remembers the frames of the last stack capture and marks them, so that the next one
// only walks newer frames. Check that the time doesn't grow with the depth, and that captures
// are right after frames were left, entered or moved on.

const capture = () => { new Promise(() => {}); };
function recurse(n) {
  if (n === 0) {
    return 0;
  }
  capture();
  return recurse(n - 1) + 1;
}
function time(f) {
  const start = Date.now();
  f();
  return Date.now() - start;
}
// The same number of captures at two depths. Linear time gives a ratio near 1, and quadratic time
// one of 4. A single attempt can fail on a busy machine.
let isLinear = false;
for (let i = 0; i < 10 && !isLinear; i++) {
  const shallow = time(() => {
    for (let j = 0; j < 4; j++) {
      recurse(1000);
    }
  });
  isLinear = time(() => recurse(4000)) < 2.5 * shallow + 25;
}
assertEq(isLinear, true);

const frames = stack => stack.split("\n").map(l => l.replace(/@.*?:(\d+):(\d+)$/, ":$1:$2"));
const names = stack => frames(stack).map(f => f.split(":")[0]).join();
function plain() { return new Error().stack; }
function twice() { const a = plain(); const b = plain(); return [a, b]; }
function first() { capture(); return plain(); }
function second() { return plain(); }
function down(n, f) { return n ? down(n - 1, f) : f(); }
function throws(n) {
  capture();
  if (n === 0) {
    throw new Error();
  }
  throws(n - 1);
}

for (let i = 0; i < 40; i++) {
  if (i % 7 === 3) {
    minorgc();
  }
  // One frame that has moved on between two captures.
  const [a, b] = down(2, twice);
  assertEq(names(a), "plain,twice,down,down,down,,");
  assertEq(names(b), names(a));
  assertEq(frames(a)[1] === frames(b)[1], false);
  // The same function at the same position, from two callers.
  assertEq(names(first()), "plain,first,,");
  assertEq(names(second()), "plain,second,,");
  try {
    throws(i % 9);
  } catch (e) {
    assertEq(names(e.stack), "throws,".repeat(i % 9 + 1) + ",");
  }
  assertEq(names(plain()), "plain,,");
}
