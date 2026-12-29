// Compiled code takes a predicted method from a cell that is armed for the receiver's
// prototype. An object without a prototype must not match an unarmed cell, or the method
// is called although the object doesn't have it.
class A {
  constructor(x) { this.x = x; this.y = 1; }
  get() { return this.x; }
}
const setProto = (0, eval)("(o, p) => Object.setPrototypeOf(o, p)");
function call(o) { return o.get(); }
function make(x) { const o = new A(x); setProto(o, null); return o.get(); }
function throws(f) {
  try { f(); } catch (e) { return e instanceof TypeError; }
  return false;
}
function check(i) {
  assertEq(throws(() => make(i)), true);
  assertEq(throws(() => call(setProto(new A(i), null))), true);
}
// Before the cells are armed.
check(1);
for (let i = 0; i < 9; i++) {
  assertEq(call(new A(i)), i);
  check(i);
  // Each of these unarms the cells.
  const { get } = A.prototype;
  if (i % 3 === 0) A.prototype.get = get;
  if (i % 3 === 1) gc();
  if (i % 3 === 2) { delete A.prototype.get; A.prototype.get = get; }
  check(i);
}
