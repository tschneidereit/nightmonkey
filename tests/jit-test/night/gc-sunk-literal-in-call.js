// The compiler makes the argument literal right before it enters the inlined `values`. The literal
// must be allocated in the caller's frame, because a GC in the callee's frame would scan what
// an earlier call left there. This test needs an engine with GC zeal.

function values() {
  const a = [];
  for (let i = 0; i < arguments.length; i++) {
    a.push(arguments[i]);
  }
  return a;
}
function one(i) { return { v: values({ id: i }) }; }
function three(i) { return { v: values({ id: i, s: [i] }, i + 0.5, "x" + i) }; }

if (typeof gczeal === "function") {
  gczeal(7, 1);
}
for (let i = 0; i < 100; i++) {
  assertEq(one(i).v[0].id, i);
  assertEq(three(i).v[0].s[0], i);
}
