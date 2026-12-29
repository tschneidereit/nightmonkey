// Stores and definitions with a symbol or a computed name keep what is known about the fields of
// the object's class only if they change none of them.

const state = Symbol("state");
class Cursor {
  constructor(text) {
    this.text = text;
    this.pos = 0;
    this[state] = "start";
    this.step = 1;
  }
  next() {
    const at = this.pos;
    this.pos = at + this.step;
    return this.text.charCodeAt(at) | 0;
  }
}
function set(o, key, value) { o[key] = value; }
function define(o, key, desc) { Object.defineProperty(o, key, desc); }

const changes = [
  // These don't change a field.
  [c => { c[state] = "text"; }, "98,99"],
  [c => set(c, "extra", 1), "98,99"],
  // These do.
  [c => set(c, "pos", "1"), "98,0"],
  [c => define(c, "pos", { value: "2" }), "99,0"],
  [c => define(c, "pos", { get() { return 1; }, set() {} }), "98,98"],
  // The getter of a descriptor changes a field.
  [c => define(c, state, { get value() { c.pos = "2"; } }), "99,0"],
];
for (let i = 0; i < 20; i++) {
  for (const [change, want] of changes) {
    const c = new Cursor("abcdef");
    assertEq(c.next(), 97);
    change(c);
    assertEq([c.next(), c.next()].join(), want, String(change));
  }
}

// A setter for the symbol, on the prototype or in a proxy, changes a field.
class Watched extends Cursor { set [state](v) { this.pos = v; } }
const handler = { set(target, key, v) { target.pos = v; return true; } };
for (let i = 0; i < 20; i++) {
  const watched = new Watched("abc"), c = new Cursor("abc"), proxy = new Proxy(c, handler);
  watched[state] = "1";
  proxy[state] = "1";
  for (const o of [watched, c]) {
    assertEq(o.next(), 98);
    assertEq(o.pos, "11");
  }
}
