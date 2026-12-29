// A `new` site caches the empty object that it makes together with its prototype. It must
// not use it for another prototype: neither for one that replaced it, nor for one that a
// minor GC puts at the address of an earlier one.

function G(x) { this.x = x; }
function makeG() { return new G(1); }
function replaced() {
  for (let k = 0; k < 10; k++) {
    G.prototype = { id: k };
    if (k === 0) gc();
    for (let i = 0; i < 5; i++) assertEq(makeG().id, k);
  }
}
replaced();

function round(i) {
  const Local = function () { this.name = i; };
  Local.prototype = Object.create(Error.prototype);
  const make = () => new Local();
  for (let k = 0; k < 3; k++) {
    const object = make();
    assertEq(Object.getPrototypeOf(object), Local.prototype);
    assertEq(object.name, i);
  }
}
for (let i = 0; i < 200; i++) {
  round(i);
  minorgc();
}
