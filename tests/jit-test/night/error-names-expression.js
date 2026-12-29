// An error thrown by compiled code names the expression that it is about, as the interpreter does,
// and a `SyntaxError` of the `RegExp` constructor has a position.

const o = { u: undefined, num: 5, prim: { [Symbol.toPrimitive]: 1 } };
const cases = [
  [(o, x) => o.nope(1, x), "o.nope is not a function"],
  [o => o.nope(...[1, 2]), "o.nope is not a function"],
  [o => new o.nope(1, 2), "o.nope is not a constructor"],
  [o => o.u.x, `can't access property "x", o.u is undefined`],
  [(o, x) => o.u[x], "can't access property 7, o.u is undefined"],
  [(o, x) => { o.u[x] = 1; }, "can't access property 7, o.u is undefined"],
  [o => { for (const q of o.num); }, "o.num is not iterable"],
  [(o, x) => o instanceof x, "invalid 'instanceof' operand x"],
  [o => { class A extends o.num {} }, "class heritage o.num is not an object or null"],
  [o => -o.prim, "can't convert o.prim to number: " +
                 "its [Symbol.toPrimitive] property is not a function"],
  // The value comes from a native, so there is no expression for it.
  [o => new Map([5]), "iterable for Map should have array-like objects"],
];
function caught(f) {
  try {
    f(o, 7);
  } catch (e) {
    return e;
  }
}
for (let i = 0; i < 3; i++) {
  for (const [f, want] of cases) {
    assertEq(caught(f).message, want);
  }
}

// The caller isn't compiled and has other expressions at the same place of its stack.
globalThis.callee = o => o.nope(1);
evaluate(`
  var message, wrong = { nope() { return callee(o); } };
  try { wrong.nope(wrong.nope, 1); } catch (e) { message = e.message; }
`);
assertEq(message, "o.nope is not a function");

// The engine converts a value that it can't name to source, which runs the traps of a proxy.
const proxy = new Proxy(async function () {}, { get() { throw "trap ran"; } });
assertEq(caught(() => { class A extends proxy {} }).message, "proxy is not a constructor");

const line = caught(() => { throw new Error(); }).lineNumber;
assertEq(caught(() => RegExp("(")).lineNumber, line + 1);
