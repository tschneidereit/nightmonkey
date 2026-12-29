// A check for a private name remembers its result for the object's shape. Check that it depends on
// the name too, and that it sees an object gain a name.

class Returning { constructor(o) { return o; } }
function makeMarker() {
  return class extends Returning {
    #mark = 1;
    static has(o) { return #mark in o; }
    static get(o) { return o.#mark; }
  };
}
function check(Marker, o, has) {
  assertEq(Marker.has(o), has);
  let got;
  try { got = Marker.get(o); } catch (e) { got = e instanceof TypeError; }
  assertEq(got, has ? 1 : true);
}

// The same sites with different names. Then objects of one shape, some of which gain the name.
const First = makeMarker(), Second = makeMarker();
const object = { a: 1 };
new First(object);
for (let i = 0; i < 40; i++) {
  if (i === 20) new Second(object);
  check(First, object, true);
  check(Second, object, i >= 20);
}
for (let i = 0; i < 30; i++) {
  const o = { b: i };
  check(First, o, false);
  if (i % 3 === 0) new First(o);
  check(First, o, i % 3 === 0);
}

// An object in dictionary mode, a function, which gets its `name` on the first use, and a proxy,
// whose traps aren't called.
const dictionary = {};
for (let i = 0; i < 200; i++) dictionary["p" + i] = i;
for (let i = 0; i < 199; i++) delete dictionary["p" + i];
const trap = () => { throw new Error("trap"); };
const proxy = new Proxy({}, { has: trap, get: trap, defineProperty: trap });
for (const o of [dictionary, function f() {}, proxy]) {
  for (let i = 0; i < 20; i++) check(First, o, false);
  new First(o);
  for (let i = 0; i < 20; i++) {
    if (i === 10 && typeof o === "function") assertEq(o.name, "f");
    check(First, o, true);
  }
}
