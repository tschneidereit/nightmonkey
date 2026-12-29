// A constructor calls a function that isn't inlined once its object has all fields. The
// object is stamped before the call, also if a local or the stack has a copy of it. The
// field initializer with `eval` isn't inlined, and leaves the object under construction.
let depth = 0;
function describe(v) {
  // A function with a `finally` isn't inlined.
  try { depth++; } finally { depth--; }
  return typeof v;
}
class Fields {
  #e = 2.5;
  #c = 9;
  x = null;
  p = eval("[1]");
  constructor(u) {
    this.x = u;
    if (u === 14) Object.freeze(this);
    if (this.#e) {
      describe(#e in this);
    } else {
      describe(1);
    }
    this.#c = describe(this.#c);
  }
  static read(o) { return [o.#e, o.#c, o.x, o.p].join(); }
}
class Copy {
  a = 1;
  b = eval("2");
  constructor(u) {
    let self = this;
    if (u % 7 === 3) self = this;
    self.b = 3;
    self.a = describe(self.b);
    this.b = describe(self);
  }
}
for (let i = 0; i < 30; i++) {
  assertEq(Fields.read(new Fields(i)), `2.5,number,${i},1`);
  const c = new Copy(i);
  assertEq([c.a, c.b].join(), "number,object");
}
