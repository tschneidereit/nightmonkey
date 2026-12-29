// An assignment to a global puts the global object on the stack before its right
// side runs. If a getter there throws, only the throw block needs that object. In
// a function with a handler, `this` is live there too, with a known layout. MIR
// must still accept the function, which `--strict-coverage` checks.
var seen = 0;
function C(p) { this.p = p; }
Object.defineProperty(C.prototype, "boom", {
  get() {
    if (this.p === 3) {
      throw new Error("boom");
    }
    return this.p + 1;
  },
});
C.prototype.f = function (v) {
  v += this.p;
  try {
    seen = this.boom + v;
    return seen;
  } catch (e) {
    return e.message + v + this.p + seen;
  }
};
for (let n = 0; n < 10; n++) {
  assertEq(new C(2).f(1), 6);
  assertEq(new C(3).f(1), "boom436");
}
