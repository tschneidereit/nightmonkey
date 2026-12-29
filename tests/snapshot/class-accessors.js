// The compiler finds the getters and setters of classes and literals and inlines them. Check that
// each access runs the one that the object has at that time, with the right `this`.

function same(got, want) {
  if (got !== want) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

class Box {
  constructor(v) { this._v = v; }
  get v() { return this._v; }
  set v(x) { this._v = x; }
}
class Overrides extends Box {
  get v() { return super.v + 1; }
  set v(x) { super.v = x * 2; }
}
class Inherits extends Box { constructor(v) { super(v); this.z = 2; } }
const literal = { _v: 5, get v() { return this._v; }, set v(x) { this._v = x * 3; } };

function read(o) { return o.v; }
function write(o, x) { o.v = x; return o._v; }
function sumInLoop(o) {
  let s = 0;
  for (let i = 0; i < 10; i++) {
    o.v = i;
    s += o.v;
  }
  return s;
}

function main() {
  for (let i = 0; i < 50; i++) {
    same(write(new Box(0), i), i);
    same(write(new Overrides(0), i), 2 * i);
    same(write(literal, i), 3 * i);
    const receivers = [new Box(i), new Overrides(i), literal, { v: "data" }];
    same(receivers.map(read).join(), [i, i + 1, 3 * i, "data"].join());
    same(sumInLoop(new Inherits(0)), 45);
  }

  // Changes of the prototypes between an instance and the accessor.
  const o = new Inherits(1);
  const check = want => {
    for (let i = 0; i < 10; i++) same(read(o), want);
  };
  check(1);
  Object.defineProperty(Inherits.prototype, "v", { get: () => "between", configurable: true });
  check("between");
  Object.defineProperty(Inherits.prototype, "v", { value: "data" });
  check("data");
  delete Inherits.prototype.v;
  check(1);
  Object.setPrototypeOf(Inherits.prototype, new Proxy(Box.prototype, { get: () => "proxy" }));
  check("proxy");
}
