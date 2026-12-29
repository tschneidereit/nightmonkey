// A setter gets an object literal and can throw. The compiler makes the literal once for the setter
// from the accessor cache, and once for the generic set. Both can throw to one block, which
// gets the literal as a param. The compiler must accept such a function (--strict-coverage).

function A() { this._x = null; this.q = 1; }
Object.defineProperty(A.prototype, "x", {
  get() { return this._x; },
  set(v) {
    if (v.a % 5 === 0) {
      throw new Error("no " + v.a);
    }
    this._x = v;
  },
});
A.prototype.afterTry = function (v) {
  try { v += this.q; } catch (e) { v = 1; }
  this.x = { a: v };
  return this.q + v;
};
A.prototype.inTry = function (v) {
  v += this.q;
  try { this.x = { a: v }; } catch (e) { v = e.message; }
  return this.q + v;
};

function check(got, want) {
  if (got !== want) {
    throw new Error(`got ${got}, want ${want}`);
  }
}
function afterTry(o, v) {
  try { return o.afterTry(v); } catch (e) { return e.message; }
}
function main() {
  const o = new A();
  for (let i = 1; i < 20; i++) {
    if (i === 10) {
      gc();
    }
    const throws = i % 5 === 0;
    check(afterTry(o, i - 1), throws ? "no " + i : i + 1);
    check(o.x.a, throws ? i - 1 : i);
    check(o.inTry(i - 1), throws ? "1no " + i : i + 1);
    check(o.x.a, throws ? i - 1 : i);
  }
}
