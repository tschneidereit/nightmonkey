// Compiled code compares a private name with the symbol of the first evaluation of its class that
// it meets. Check objects of other evaluations, objects that get the field from elsewhere, and
// objects under construction.

function isTypeError(f, ...args) {
  try { f(...args); } catch (e) { return e instanceof TypeError; }
  return false;
}

function makeClass(k) {
  return class {
    #a = k;
    #b;
    constructor(b) { this.#b = b; }
    static get(o) { return o.#a + o.#b; }
    static has(o) { return #a in o; }
    static set(o, v) { o.#b = v; }
  };
}
const classes = [makeClass(0), makeClass(10)];
for (let i = 0; i < 20; i++) {
  const objects = classes.map(C => new C(i));
  classes.forEach((C, c) => objects.forEach((o, k) => {
    assertEq(C.has(o), c === k);
    if (c === k) {
      C.set(Object.freeze(o), i + 1);
      assertEq(C.get(o), 10 * k + i + 1);
    } else {
      assertEq(isTypeError(C.get, o), true);
      assertEq(isTypeError(C.set, o, 1), true);
    }
  }));
}

// The parent class returns an object with a layout, which gets a field with the same description.
class Point {
  #x;
  constructor(x) { this.#x = x; }
  static get(o) { return o.#x; }
}
class Stamp extends (class { constructor(o) { return o; } }) {
  #x = 1;
  static bump(o) { return ++o.#x; }
}
function stamp(i) {
  const point = new Stamp(new Point(i));
  assertEq(Stamp.bump(point), 2);
  assertEq(Point.get(point), i);
  assertEq(isTypeError(() => new Stamp(point)), true);
}

// The names that an object under construction has are known without a check.
class Partial {
  #a = #b in this;
  #b = #a in this;
  static show(o) { return `${o.#a},${o.#b}`; }
}
function partial() { assertEq(Partial.show(new Partial()), "false,true"); }

// The fields and their names are past the fixed slots of the object and of the environment.
const names = Array.from({ length: 40 }, (_, i) => `#f${i}`);
const Many = new Function(`return class {
  ${names.map((name, i) => `${name} = ${i};`).join("\n")}
  sum() { return ${names.map(name => `this.${name}`).join(" + ")}; }
}`)();
function many() { assertEq(new Many().sum(), 780); }

for (let i = 0; i < 20; i++) {
  stamp(i);
  partial();
  many();
}
