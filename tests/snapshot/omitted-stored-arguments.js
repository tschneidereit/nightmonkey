// `finish(type)` stores `undefined` in a field if its second argument is left out. Check
// fields that are filled from formals, with calls that pass fewer arguments, also through a
// function in between.

class Parser {
  constructor(input) { this.input = input; this.pos = 0; this.type = ""; this.value = null; }
  finish(type, value) { this.type = type; this.value = value; }
  read() {
    const c = this.input[this.pos++];
    if (c === undefined) return this.finish("end");
    if (c === "+") return this.finish("plus");
    if (c === "s") return this.finish("string", c);
    return this.finish("num", c.charCodeAt(0) - 48);
  }
  parse() {
    let s = "";
    for (this.read(); this.type !== "end"; this.read()) s += this.type[0] + this.value;
    return s + this.value;
  }
}
class Point { constructor(x, y) { this.x = x; this.y = y; } sum() { return this.x + this.y; } }
class Rest extends Point { constructor(...r) { super(...r); this.z = r.length; } }
function Old(a, b, c) { this.a = a; b = b || 0; this.b = b; this.c = c; }
class Handler {
  constructor(next, done) { this.next = next; this.done = done; }
  run(v) { return this.done ? this.done(v) : this.next ? this.next(v) : v; }
}
const handler = (next, done) => new Handler(next, done);
const restHandler = (next, ...rest) => new Handler(next, rest[0]);
const early = new Parser("1+s").parse();

function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`${String(got)}, not ${String(want)}`);
}
function main() {
  same(early, "n1pundefinedssundefined");
  for (let i = 0; i < 40; i++) {
    same(new Parser("12+s+3").parse(), "n1n2pundefinedsspundefinedn3undefined");
    same(new Point(i, 1).sum(), i + 1);
    same(new Point(i).sum(), NaN);
    same(new Rest(i).y, undefined);
    same(new Rest(i, 2).sum(), i + 2);
    same(new Old(1).b, 0);
    same(new Old(1).c, undefined);
    same(handler(v => v + 1).run(i), i + 1);
    same(handler().run(i), i);
    same(restHandler(null).run(i), i);
    same(restHandler(null, v => v * 3).run(i), i * 3);
    same(handler(null, v => v * 2).run(i), i * 2);
    // A native function calls the function that fills the field.
    const o = new Point(1, 2);
    [4].forEach(function (v, k, array, missing) { this.x = missing; }, o);
    same(o.x, undefined);
  }
  print("ok");
}
