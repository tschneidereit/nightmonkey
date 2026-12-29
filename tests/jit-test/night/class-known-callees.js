// Classes at sites with a known or predicted callee: created in the function that uses
// them, as accessors and callbacks, and as the parent of a class whose `super` call throws,
// collects, or is in an arrow function.

function nameOf(f) {
  try { f(); } catch (e) { return e.name; }
  return "no exception";
}

function local(i) {
  class C { constructor(a) { this.a = a; } }
  class E extends C { constructor(a) { super(a); this.b = a; } }
  const o = new C(i), p = new E(i);
  let names = "";
  try { C(1); } catch (e) { names += e.name; }
  try { E(1); } catch (e) { names += e.name; }
  assertEq(names, "TypeErrorTypeError");
  assertEq(Object.getPrototypeOf(p), E.prototype);
  return o.a + p.a + p.b;
}

// Each of these calls a class, which throws.
class G { constructor() { this.g = 1; } }
const h = Object.defineProperty({}, "x", { get: G, set: G });
const calls = [
  () => h.x,
  () => { h.x = 1; },
  () => [1].map(G),
  () => Reflect.apply(G, {}, []),
  () => G``,
];
for (let i = 0; i < 30; i++) {
  assertEq(local(i), 3 * i);
  for (const f of calls) assertEq(nameOf(f), "TypeError", String(f));
  assertEq(new G().g, 1);
}

// Exceptions and collections in the parent, with a `finally` in the child.
let log = 0;
class T {
  constructor(v) {
    if (v % 7 === 3) throw v;
    if (v % 10 === 0) gc();
    this.v = v;
  }
}
class U extends T { constructor(v) { try { super(v); } finally { log++; } this.w = v; } }
class V extends T { constructor(v) { const init = () => super(v); init(); this.x = this.v; } }
for (let i = 0; i < 40; i++) {
  for (const C of [U, V]) {
    let got;
    try { got = new C(i); } catch (e) { got = { w: -e, x: -e }; }
    assertEq(C === U ? got.w : got.x, i % 7 === 3 ? -i : i);
  }
}
assertEq(log, 40);
