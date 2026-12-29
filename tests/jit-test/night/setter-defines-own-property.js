// A setter can define the property on its receiver, which changes the object's shape as a plain set
// does. The runtime must not cache this change and replay it for the next object, but call the
// setter again.
let calls = 0;
function data(o, name, value) {
  Object.defineProperty(o, name, { value, writable: true, enumerable: true, configurable: true });
}
class Inherited {
  a = 1;
  set x(v) { calls++; data(this, "x", v * 2); }
}
class Derived extends Inherited {
  constructor(v) { super(); this.x = v; }
}
function Plain(v) { this.a = 1; this.x = v; }
Plain.prototype = Inherited.prototype;
class Removes {
  a = 1;
  set x(v) { calls++; delete this.a; data(this, "x", v * 2); }
}
function own() {
  return { a: 1, set x(v) { calls++; data(this, "x", v * 2); } };
}
function set(o, v) { o.x = v; return JSON.stringify(o); }
function setKey(o, k, v) { o[k] = v; return JSON.stringify(o); }

for (let i = 0; i < 20; i++) {
  calls = 0;
  const want = `{"a":1,"x":${i * 2}}`;
  assertEq(set(new Inherited(), i), want);
  assertEq(setKey(new Inherited(), "x", i), want);
  assertEq(JSON.stringify(new Derived(i)), want);
  assertEq(JSON.stringify(new Plain(i)), want);
  assertEq(set(own(), i), want);
  assertEq(setKey(own(), "x", i), want);
  assertEq(set(new Removes(), i), `{"x":${i * 2}}`);
  assertEq(calls, 7);
  assertEq(set({ a: 1 }, i), `{"a":1,"x":${i}}`);
}

// A setter that removes itself and another property, before it sets the property.
for (let round = 0; round < 3; round++) {
  class Once {
    constructor() { this.a = 1; this.b = 2; }
    set x(v) { delete Once.prototype.x; delete this.b; this.x = v * 5; }
  }
  assertEq(set(new Once(), 1), `{"a":1,"x":5}`);
  for (let i = 0; i < 10; i++) {
    assertEq(set(new Once(), i), `{"a":1,"b":2,"x":${i}}`);
  }
}
