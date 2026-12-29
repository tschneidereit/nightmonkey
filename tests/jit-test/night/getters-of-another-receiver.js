// `super.x` looks `x` up on one object and passes another one to a getter. A constructor whose
// allocation is moved also reads properties from the prototype instead of the new object. Check
// that the engine's getters get the right receiver.

const source = new Map([[1, 2]]);
// The analysis doesn't see that `otherName` is defined with a getter.
const define = Object["define" + "Property"];
const { get } = Object.getOwnPropertyDescriptor(Map.prototype, "size");
Reflect.apply(define, Object, [Map.prototype, "other" + "Name", { get }]);

class Method {
  size() { return super.size; }
  otherName() { return super.otherName; }
}
Object.setPrototypeOf(Method.prototype, source);
function MadeSize(v) { this.a = v; this.b = this.size; }
function MadeOtherName(v) { this.a = v; this.b = this.otherName; }
MadeSize.prototype = MadeOtherName.prototype = source;
gc();

function result(f) {
  try {
    return f();
  } catch (e) {
    return e.constructor.name;
  }
}
const { size, otherName } = Method.prototype;
for (let i = 0; i < 20; i++) {
  assertEq(result(() => size.call({})), "TypeError");
  assertEq(result(() => size.call(new Map())), 0);
  assertEq(result(() => otherName.call({})), "TypeError");
  assertEq(result(() => otherName.call(new Map())), 0);
  assertEq(result(() => new MadeSize(i).b), "TypeError");
  assertEq(result(() => new MadeOtherName(i).b), "TypeError");
}

// Data that the read can serve, and a proxy that needs the right receiver.
for (const [proto, want] of [
  [{ size: "data" }, "data"],
  [{}, undefined],
  [new Proxy({}, { get: (target, key, receiver) => receiver.v }), 5],
]) {
  Object.setPrototypeOf(Method.prototype, proto);
  for (let i = 0; i < 20; i++) {
    assertEq(size.call({ v: 5 }), want);
  }
}
