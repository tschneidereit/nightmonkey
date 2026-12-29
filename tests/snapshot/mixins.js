// Classes that one function makes share their scripts and the shapes of their prototypes, but not
// their parents, variables and accessors. Check `super` in them, and in object literals.

function same(got, want) {
  if (String(got) !== String(want)) throw new Error(`got ${got}, want ${want}`);
}

class Root { constructor(a) { this.a = a; } m() { return "root"; } }
class Other { constructor(a) { this.o = a; this.a = -a; } m() { return "other"; } }
const accessors = (Base, n) => class extends Base {
  get v() { return n; }
  set v(x) { this.w = [n, x]; }
};
const reads = (Base, n) => class extends Base {
  constructor(a) { super(a + n); this.c = n; }
  get v() { return super.v; }
  set v(x) { super.v = x; }
  all() { return [super.v, super.m()]; }
};
const make = n => reads(accessors(n % 2 ? Root : Other, n), n);
function literal(n) {
  const proto = { get v() { return n; }, k: n, m() { return "m" + n; } };
  return { __proto__: proto, all() { return [super.v, super.k, super.m()]; } };
}
const tags = [0, 1, 2, 3];
const early = [tags.map(make), tags.map(literal)];

function get(o) { return o.v; }
function set(o, x) { o.v = x; return o.w; }

function check([classes, literals]) {
  for (let r = 1; r <= 20; r++) {
    for (const n of tags) {
      const o = new classes[n](r), odd = n % 2 === 1;
      same(Object.entries(o), odd ? ["a", r + n, "c", n] : ["o", r + n, "a", -r - n, "c", n]);
      same(get(o), n);
      same(set(o, r), [n, r]);
      same(o.all(), [n, odd ? "root" : "other"]);
      same(literals[n].all(), [n, n, "m" + n]);
    }
  }
}

function main() {
  const late = [tags.map(make), tags.map(literal)];
  for (let i = 0; i < 2; i++) {
    check(early);
    check(late);
    // The caches must not keep what moves or dies.
    gc();
  }
}
