// The compiler makes a function's arguments object only where it leaves the
// optimized code, here in a block with its own environment. The object must get
// the function's environment, not the block's.
let sink;
function g() {
  var v = 1, s = 0;
  for (let i = 0; i < 3; i++) {
    sink = () => i + v;
    s = s + arguments[0] * (i + 1);
  }
  return s;
}
for (let i = 0; i < 300; i++) assertEq(g(1), 6);
assertEq(g("2"), 12);
assertEq(g({ valueOf() { return 3; } }), 18);
assertEq(g(1.5), 9);
gc();
