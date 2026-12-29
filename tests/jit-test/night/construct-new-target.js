// The object that a constructor receives has the prototype of `new.target`, not of the
// constructor. Compiled code caches the empty object of a construct site. Check that a
// `super` call doesn't reuse it for another `new.target`.

function check(object, prototype) {
  assertEq(Object.getPrototypeOf(object), prototype);
}
function FunctionParent(a) { this.a = a; }
class ClassParent { constructor(a) { this.a = a; } }

for (const Parent of [FunctionParent, ClassParent]) {
  // The first objects made at the `super` call have the parent's own prototype.
  const Child = class extends Parent { constructor(a) { super(a); this.b = a; } };
  for (let i = 0; i < 20; i++) check(Reflect.construct(Child, [i], Parent), Parent.prototype);
  for (let i = 0; i < 20; i++) {
    const child = new Child(i);
    check(child, Child.prototype);
    assertEq(child.a + child.b, 2 * i);
  }
  const children = [class extends Child {}, class extends Child {}, class extends Child {}];
  for (let i = 0; i < 60; i++) {
    const C = children[i < 30 ? Math.floor(i / 10) : i % 3];
    check(new C(i), C.prototype);
  }

  // The `prototype` of `new.target` changes, isn't an object, or runs code.
  function Target() {}
  for (let i = 0; i < 20; i++) {
    if (i >= 10) Target.prototype = {};
    check(Reflect.construct(Child, [i], Target), Target.prototype);
  }
  Target.prototype = 1;
  let gets = 0;
  const proxy = new Proxy(Target, { get() { gets++; return Array.prototype; } });
  const getter = { get() { gets++; return Map.prototype; } };
  const bound = Object.defineProperty(Target.bind(), "prototype", getter);
  for (let i = 0; i < 20; i++) {
    check(Reflect.construct(Child, [i], Target), Object.prototype);
    check(Reflect.construct(Child, [i], proxy), Array.prototype);
    check(Reflect.construct(Child, [i], bound), Map.prototype);
  }
  assertEq(gets, 40);
}
