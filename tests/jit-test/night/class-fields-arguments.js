// Compiled constructors keep track of the properties that the object under
// construction has. Check that they see those added by a field initializer, by a
// call that isn't inlined, or by script that an op runs. A regression loses these
// properties from the third or a later object on.

function check(make, expected) {
  for (let i = 0; i < 12; i++) {
    assertEq(JSON.stringify(make(i)), JSON.stringify(expected(i)), `${make}, call ${i}`);
  }
}

class Fields {
  h = 1; o = { h: 2 }; #s = 5; e = this.h + 1; up = () => ++this.h;
  constructor(p) { this.up(); this.a = arguments[0]; this.s = this.#s; }
}
check(x => new Fields(x), x => ({ h: 2, o: { h: 2 }, e: 2, a: x, s: 5 }));
class Derived extends Fields {
  f = this.a;
  constructor() { super(...arguments); this.b = arguments.length; }
}
check(x => new Derived(x), x => ({ h: 2, o: { h: 2 }, e: 2, a: x, s: 5, f: x, b: 1 }));

// An exit in an initializer.
let seed = 1;
class Exits { h = seed; g = seed.k; constructor(p) { this.a = arguments[0]; } }
for (const s of [1, { k: 3 }]) {
  seed = s;
  check(x => new Exits(x), x => ({ h: s, g: s.k, a: x }));
}

let last;
class Escapes { h = (last = this, 1); constructor(p) { last.x = p; this.a = arguments[0]; } }
check(x => new Escapes(x), x => ({ h: 1, x, a: x }));
function add(o, v) { o.x = v; }
function Call(p) { this.b = p; if (p % 3 === 2) add(this, p); this.a = p; }
check(x => new Call(x), x => (x % 3 === 2 ? { b: x, x, a: x } : { b: x, a: x }));
function Define(p) {
  this.b = p;
  Object.defineProperty(this, "x", { value: p, enumerable: true });
  this.a = p;
}
check(x => new Define(x), x => ({ b: x, x, a: x }));
function Computed(p) { const self = this; this.b = p; self["x" + (p & 1)] = p; this.a = p; }
check(x => new Computed(x), x => ({ b: x, ["x" + (x & 1)]: x, a: x }));
function Setter(p) { this.b = p; this.s = p; this.a = p; }
Setter.prototype = { set s(v) { this.x = v; } };
check(x => new Setter(x), x => ({ b: x, x, a: x }));
function Converts(p) {
  this.b = p;
  this.n = +{ valueOf: () => { this.x = p; return 1; } };
  this.a = p;
}
check(x => new Converts(x), x => ({ b: x, x, n: 1, a: x }));
function Init() { this.x = arguments[0]; }
function Forwards(p) { this.b = p; Init.apply(this, arguments); this.a = p; }
check(x => new Forwards(x), x => ({ b: x, x, a: x }));
function Deletes(p) { this.b = p; this.x = p; delete this.b; this.a = p; }
check(x => new Deletes(x), x => ({ x, a: x }));
