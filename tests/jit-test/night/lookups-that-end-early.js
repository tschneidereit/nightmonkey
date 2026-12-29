// A lookup can end at an object whose shape doesn't have the property: functions define
// `prototype`, `name` and `length` when they are looked up, and a typed array has no inherited
// properties with numeric names such as `Infinity`. The caches must not use what the prototypes
// have.

const inherit = (o, proto) => Object.setPrototypeOf(o, proto);
function repeat(f) {
  for (let i = 0; i < 20; i++) {
    f();
  }
}

// The cache for getters. Arrow functions have no `prototype`, but the same shape as functions
// that do.
const accessors = { __proto__: Function.prototype, get prototype() { return "inherited"; } };
Object.defineProperty(Object.prototype, "Infinity", { get: () => "inherited", configurable: true });
const array = new Float64Array(3), object = {};
gc();
const getPrototype = f => f.prototype;
const infinity = o => o.Infinity;
repeat(() => {
  assertEq(getPrototype(inherit(a => a, accessors)), "inherited");
  assertEq(typeof getPrototype(inherit(function () {}, accessors)), "object");
  assertEq(infinity(object), "inherited");
  assertEq(infinity(array), undefined);
});
delete Object.prototype.Infinity;

// The engine's getters, with a function between a typed array and the getter of its length.
const lengthOf = o => o.length;
const plain = new Uint8Array(3);
const mixed = inherit(new Uint8Array(3), inherit(function (a) {}, Uint8Array.prototype));
repeat(() => {
  assertEq(lengthOf(plain), 3);
  assertEq(lengthOf(mixed), 1);
});

// A predicted method, with a typed array between the object and the method.
class Base {
  constructor() { this.a = 1; }
  NaN() { return "method"; }
  call() { return this.NaN(); }
}
class Derived extends Base {
  constructor() { super(); this.b = 1; }
}
function call(o) {
  try {
    return o.call();
  } catch (e) {
    return e.constructor.name;
  }
}
repeat(() => assertEq(call(new Derived()), "method"));
inherit(Derived.prototype, inherit(new Uint8Array(1), Base.prototype));
gc();
repeat(() => assertEq(call(new Derived()), "TypeError"));
