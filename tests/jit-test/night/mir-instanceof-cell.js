// An `instanceof` site that has cached its function must notice a changed `prototype` property and
// a new @@hasInstance, and must leave bound functions, proxies and primitives to the runtime.

function test(x, C) { return x instanceof C; }
function warm(C) {
  const x = new C();
  for (let i = 0; i < 20; i++) {
    assertEq(test(x, C), true);
    assertEq(test(i, C), false);
    assertEq(test({}, C), false);
  }
  return x;
}

// The value of `prototype` changes without a new shape.
function A() {}
const a = warm(A);
A.prototype = {};
assertEq(test(a, A), false);
assertEq(test(new A(), A), true);
A.prototype = 3;
let error;
try {
  test(a, A);
} catch (e) {
  error = e;
}
assertEq(error instanceof TypeError, true);

// An own @@hasInstance, then one on a prototype before Function.prototype.
const never = { value: () => false };
function B() {}
const b = warm(B);
Object.defineProperty(B, Symbol.hasInstance, never);
assertEq(test(b, B), false);
class C {}
const between = Object.create(Function.prototype);
Object.setPrototypeOf(C, between);
const c = warm(C);
Object.defineProperty(between, Symbol.hasInstance, never);
assertEq(test(c, C), false);

function D() {}
const d = warm(D);
const bound = D.bind(null), proxied = new Proxy(D, {});
const trap = new Proxy({}, { getPrototypeOf: () => D.prototype });
for (let i = 0; i < 20; i++) {
  assertEq(test(d, bound) && test(d, proxied) && test(d, D), true);
  assertEq(test(Object.create(trap), D), true);
}
