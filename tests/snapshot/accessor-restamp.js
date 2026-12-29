// The setter of `b` adds a field, which gives the object a longer layout. If the setter is inlined
// into the constructor, the constructor must not rely on the shorter layout anymore.

function init(p) { this.b = p; }
class Point {
  get b() { return this._b; }
  set b(v) { this._b = v; }
  constructor(p, q) {
    init.call(this, p);
    this.y = p;
    this.b = 0;
    if (q) {
      this.y = this._b + q;
    }
  }
}
class Derived extends Point {
  constructor(p, q) { super(p, q); this.z = this.y; this.b = p + 1; }
}
const early = new Derived(3, 0);

function check(o, y, b, keys) {
  if (o.y !== y || o.b !== b || Object.keys(o).join() !== keys) {
    throw new Error(JSON.stringify(o));
  }
}
function main() {
  check(early, 3, 4, "_b,y,z");
  for (let i = 0; i < 40; i++) {
    const q = i & 1;
    check(new Point(i, q), q ? 1 : i, 0, "_b,y");
    check(new Derived(i, q), q ? 1 : i, i + 1, "_b,y,z");
    check(new Point("s", "t"), "0t", 0, "_b,y");
  }
}
