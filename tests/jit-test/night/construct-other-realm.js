// `new` of a constructor from another realm, whose code isn't compiled, creates the object
// in that realm.

const g = newGlobal({ sameCompartmentAs: this });
g.evaluate("function Other(x) { this.x = x; } class OtherClass { constructor(x) { this.x = x; } }");
const { Other } = g;
const OtherClass = g.evaluate("OtherClass");
Other.prototype = null;
function Own(x) { this.x = x; }

function construct(C, x) { return new C(x); }

for (let i = 0; i < 20; i++) {
  for (const [C, realm] of [[Other, g], [OtherClass, g], [Own, globalThis]]) {
    const o = construct(C, i);
    assertEq(o.x, i);
    assertEq(objectGlobal(o), realm);
  }
  // Without an object as its `prototype`, the realm's default is used.
  assertEq(Object.getPrototypeOf(construct(Other, i)), g.Object.prototype);
}
