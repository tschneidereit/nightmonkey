// The classes of a family store values of different types in the same field. Check that a
// method they all inherit reads and writes it, and that a method of one class, compiled for
// the type its constructor stores, still works after the inherited one stored another.

class A {
  constructor(v) { this.v = v; this.k = 1; }
  put(v) { this.v = v; }
  get() { return this.v; }
  use() { return this.v + 1; }
}
class B extends A { constructor() { super(1); this.b = 2; } use() { return this.v * this.b; } }
class C extends A { constructor() { super("s"); this.c = "t"; } use() { return this.v + this.c; } }
class D extends A {
  constructor() { super({ z: 1 }); this.d = { w: 2 }; }
  use() { return this.v.z + this.d.w; }
}
const make = () => [new A(1), new B(), new C(), new D()];
const early = make();
const want = [v => v + 1, v => v * 2, v => v + "t", v => v.z + 2];
const values = [1, 2.5, "x", { z: 5 }, null, undefined, true];

function run(f) {
  try { return f(); } catch (e) { return e.name; }
}
function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}
function main() {
  for (let r = 0; r < 20; r++) {
    // Each object keeps the types that its class predicts.
    make().forEach((o, i) => {
      const v = [r, r, "q", { z: r }][i];
      o.put(v);
      same(o.use(), want[i](v));
    });
    for (const v of values) {
      for (const objects of [early, make()]) {
        objects.forEach((o, i) => {
          o.put(v);
          same(o.get(), v);
          same(run(() => o.use()), run(() => want[i](v)));
        });
      }
    }
  }
  print("ok");
}
