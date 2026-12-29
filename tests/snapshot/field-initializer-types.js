// Field initializers that aren't inlined add their field through the runtime, which keeps the
// prediction of the fields' types if the value has the predicted one. Check values of other types,
// a field past the 16th, objects with another field order, and definitions that aren't adds.

function same(got, want) {
  if (got !== want) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

let a = 1, flip = false;
class Simple { p = a; q = this.p; sum() { return this.p + this.q; } }
class Wide {
  f0 = a; f1 = 1; f2 = 2; f3 = 3; f4 = 4; f5 = 5; f6 = 6; f7 = 7; f8 = 8;
  f9 = 9; f10 = 10; f11 = 11; f12 = 12; f13 = 13; f14 = 14; f15 = 15; f16 = a; f17 = 17;
  sum() { return this.f0 + this.f16 + this.f17; }
}
// The first field is conditional, so the others can be in other slots.
class Order { constructor(x) { if (flip) this.z = x; } }
class Ordered extends Order {
  m = a;
  constructor(x) { super(x); if (!flip) this.z = x; }
  sum() { return this.m + this.z; }
}
// More uses of each class than the compiler inlines.
function many() {
  return [
    new Simple().sum(), new Simple().sum(), new Simple().sum(), new Simple().sum(),
    new Wide().sum(), new Wide().sum(), new Wide().sum(), new Wide().sum(),
    new Ordered(1).sum(), new Ordered(1).sum(), new Ordered(1).sum(), new Ordered(1).sum(),
  ].join();
}
const early = many();

const getter = { get() { return "g"; }, configurable: true };
class Getter { constructor() { Object.defineProperty(this, "v", getter); } }
class Field extends Getter { v = a; }
class On extends (class { constructor(o) { return o; } }) { v = a; }

function main() {
  same(many(), early);
  for (a of [1, 0.5, "s", 2147483647, null, 1]) {
    for (flip of [false, true, false]) {
      const all = [a + a, a + a + 17, a + 1];
      const want = all.flatMap(sum => [sum, sum, sum, sum]).join();
      for (let i = 0; i < 3; i++) same(many(), want);
    }
  }
  for (let i = 0; i < 20; i++) {
    a = i % 3 ? i : "t" + i;
    same(new Field().v, a);
    same(new On({ v: 0 }).v, a);
  }
}
