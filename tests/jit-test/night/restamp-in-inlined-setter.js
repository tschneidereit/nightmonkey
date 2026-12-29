// A setter adds a field after the constructor, which gives the object the longer layout.
// The guard before the inlined setter doesn't cover a read after it.
class Base {
  get y() { return this._y; }
  set y(v) { this._y = v; }
  constructor(p) {
    this.x = 0;
    try { missing.f(this, 2); } catch (e) { this.x = "c"; }
    this.b = 2147483647;
    this.fn = () => this.b;
    this.y = p + 1;
    this.fn = () => this.y;
  }
}
class Derived extends Base {
  set(v) { this.y = v; return this.x; }
}

function run(i) {
  const o = new Derived(i);
  return [o.set(i + 5), o.fn(), ...Object.keys(o)].join();
}
function base(i) {
  const o = new Base(i);
  return o.x + o.fn();
}

for (let i = 0; i < 40; i++) {
  assertEq(run(i), `c,${i + 5},x,b,fn,_y`);
  assertEq(base(i), "c" + (i + 1));
}
