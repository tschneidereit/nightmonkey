// `Object.defineProperty` is compiled if a script mentions it. Compiled code must still notice its
// definitions of global variables.

var number = 1, string = "s", constant = 10;
function fn() { return "old"; }
const define = Object.defineProperty;

function reads() { return [number, string, constant, fn()].join(); }
function check(want) {
  for (let i = 0; i < 20; i++) {
    assertEq(reads(), want);
  }
}

check("1,s,10,old");
for (const [step, want] of [
  [() => Object.defineProperty(globalThis, "number", { value: 2 }), "2,s,10,old"],
  [() => Reflect.defineProperty(globalThis, "constant", { value: 11 }), "2,s,11,old"],
  [() => Object.defineProperties(globalThis, { string: { value: "t" } }), "2,t,11,old"],
  [() => define(globalThis, "fn", { value: () => "new" }), "2,t,11,new"],
  [() => define.call(null, globalThis, "number", { value: 3 }), "3,t,11,new"],
  [() => Reflect.apply(define, null, [globalThis, "constant", { value: 12 }]), "3,t,12,new"],
  [() => [4].forEach(value => define(globalThis, "number", { value })), "4,t,12,new"],
]) {
  step();
  check(want);
}
