// The parents of these classes aren't known at compile time. An object gets the layout of the
// constructor that creates it. Check that methods find the fields if the subclass changes them, and
// if the parent changes.

function same(got, want) {
  if (got !== want) throw new Error(`got ${got}, want ${want}`);
}

class Reader {
  constructor(text, pos) { this.text = text; this.pos = pos; this.end = text.length; }
  next() { return this.pos < this.end ? this.text.charCodeAt(this.pos++) : -1; }
}
// The same names with other types and in another order.
class Counter {
  constructor(text, pos) { this.end = "end"; this.pos = text; this.text = pos; }
  next() { return this.pos + this.text; }
}

const symbol = Symbol("state");
const plugins = [
  ["98,-1", P => class extends P {}],
  ["98,-1", P => class extends P {
    constructor(t, p) { super(t, p); this.more = t; this[symbol] = t; }
  }],
  ["97,98", P => class extends P { pos = "0"; }],
  ["121,-1", P => class extends P {
    get text() { return "xyz"; }
    set text(v) {}
  }],
];
const early = new (plugins[1][1](Reader))("early", 0);
class Moving extends Reader {
  constructor(text, pos) { super(text, pos); this.moved = pos; }
}

function read(C) {
  const o = new C("ab", 1);
  return [o.next(), o.next()].join();
}
function main() {
  for (let i = 0; i < 40; i++) {
    for (const [want, plugin] of plugins) {
      const C = plugin(Reader);
      for (let k = 0; k < 3; k++) same(read(C), want);
    }
    for (const [want, P] of [["98,-1", Reader], ["ab1,ab1", Counter]]) {
      Object.setPrototypeOf(Moving, P);
      Object.setPrototypeOf(Moving.prototype, P.prototype);
      for (let k = 0; k < 3; k++) same(read(Moving), want);
    }
    early.pos = 0;
    same(early.next(), 101);
  }
}
