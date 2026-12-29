// A function whose closures use its `this` reads `this` from its environment. Compiled code
// uses the frame's `this` for it. Check functions in which the two could differ, and
// constructors that add properties while a closure has the object.

class Handler {
  constructor(n) {
    this.first = () => this;
    this.n = n;
    if (n % 10 === 5) gc();
    this.last = this.first() === this;
    if (n % 7 === 3) throw this.first;
    this.get = () => this.n;
  }
}
for (let i = 0; i < 40; i++) {
  let h;
  try { h = new Handler(i); } catch (get) { h = get(); }
  assertEq(h.first() === h && h.last && h.n === i, true);
  assertEq(h.get?.(), i % 7 === 3 ? undefined : i);
}

// `this` is in the environment before `super` initializes it.
class Sub extends Handler {
  constructor() {
    const self = () => this;
    let before;
    try { self(); } catch (e) { before = e.name; }
    super(1);
    this.self = self;
    this.before = before;
  }
}
// A sloppy function wraps a primitive `this` once.
function sloppy() { const get = () => this; return [this, get()]; }
class Account {
  total = 0;
  addAll(list) { list.forEach(x => { this.total += x; }); return this.total; }
  *walk(n) { for (let i = 0; i < n; i++) yield (() => this.total + i)(); }
  async later() { const read = () => this.total; await 0; return this.total + read(); }
}
let seen;
for (let i = 0; i < 20; i++) {
  const sub = new Sub();
  assertEq(sub.self() === sub && sub.first() === sub, true);
  assertEq(sub.before, "ReferenceError");
  const [a, b] = sloppy.call(1), [c, d] = sloppy();
  assertEq(a === b && typeof a, "object");
  assertEq(c === globalThis && d === globalThis, true);
  const account = new Account();
  assertEq(account.addAll([i, 1]), i + 1);
  assertEq([...account.walk(2)].join(), `${i + 1},${i + 2}`);
  account.later().then(v => { seen = v; });
  drainJobQueue();
  assertEq(seen, 2 * i + 2);
}
