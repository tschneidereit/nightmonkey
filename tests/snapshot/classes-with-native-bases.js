// A class whose outermost parent is a native function gets no layout, since that function
// allocates its objects. The mixin's class has a native parent and a compiled one.

class Matrix extends Array {
  constructor(n) { super(n); this.rows = n; this.columns = 2; }
  get(i) { return this[i] + this.rows; }
}
class Problem extends Error {
  constructor(n) { super(); this.code = n; this.y = 2; }
  sum() { return this.code + this.y; }
}
class Base { constructor(n) { this.p = n; this.q = 2; } sum() { return this.p + this.q; } }
const mix = P => class extends P {
  constructor(...a) { super(...a); this.k = 1; }
  mixed() { return this.k; }
};
class MixedArray extends mix(Array) {
  constructor(n) { super(n); this.v = 3; }
  own() { return this.v; }
}
class MixedBase extends mix(Base) {
  constructor(n) { super(n); this.w = 4; }
  own() { return this.w; }
}

function same(got, want) {
  if (got !== want) throw new Error(`got ${got}, want ${want}`);
}
function main() {
  for (let i = 0; i < 40; i++) {
    const m = new Matrix(3), a = new MixedArray(2), b = new MixedBase(i);
    m[1] = i;
    same(m.get(1) + m.length, i + 6);
    same(new Problem(i).sum(), i + 2);
    same(a.own() + a.mixed() + a.length, 6);
    same(Array.isArray(a), true);
    same(b.own() + b.mixed() + b.sum(), i + 7);
  }
  print("ok");
}
