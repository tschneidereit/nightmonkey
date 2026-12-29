// Constructors call methods on `this` before the object has all its fields. The methods call
// others, loop, and also run on finished objects. Check the results of both.
class Table {
  constructor(n) {
    this.n = n;
    this.rows = this.fill(n);
    this.sum = this.total();
    this.label = this.name();
  }
  fill(n) {
    const r = [];
    for (let i = 0; i < this.size(n); i++) r.push(this.scale(i));
    return r;
  }
  size(n) { return n + (this.sum === undefined ? 0 : 1); }
  scale(i) { return i * 2 + (this.rows ? 1 : 0); }
  total() {
    let s = 0;
    for (const x of this.rows) s += this.add(x);
    return s;
  }
  add(x) { return this.label === undefined ? x : -x; }
  name() { return `${this.n}:${this.sum}`; }
}
class Sub extends Table {
  constructor(n) { super(n); this.extra = this.scale(1); }
  scale(i) { return this.extra === undefined ? super.scale(i) : i; }
}
function same(got, want) {
  if (got !== want) throw new Error(`got ${got}, want ${want}`);
}
function check(o, first, extra) {
  const { n } = o, sum = n * (n - 1);
  same([o.rows.length, o.sum, o.label, o.extra].join(), [n, sum, `${n}:${sum}`, extra].join());
  const again = o.fill(n);
  same(`${again.length},${again[0]},${o.total()}`, `${n + 1},${first},${0 - sum}`);
}
const early = [new Table(5), new Sub(5)];

function main() {
  for (let i = 1; i < 40; i++) {
    check(new Table(i % 10), 1, undefined);
    check(new Sub(i % 10), 0, 3);
  }
  check(early[0], 1, undefined);
  check(early[1], 0, 3);
}
