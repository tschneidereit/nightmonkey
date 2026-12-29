// The accessor cache checks the shapes of the receiver and of the holder. Neither changes if one of
// the holder's accessors was changed before, or if a prototype between the two changes after
// the engine has stopped giving the holder a new shape for that.

function define(proto, tag) {
  const attributes = { configurable: true, enumerable: true };
  // The second call changes the accessor, after which the prototype keeps its shape.
  Object.defineProperty(proto, "f", { ...attributes, get() { return tag + this._f; } });
  Object.defineProperty(proto, "f", { ...attributes, set(v) { this._f = v; this.by = tag; } });
}
function A() { this._f = 0; this.by = ""; }
define(A.prototype, "a");
function B() { A.call(this); }
B.prototype = Object.create(A.prototype);
const object = new B();

const others = ["x", "y"].map(tag => {
  const proto = Object.create(A.prototype);
  define(proto, tag);
  return proto;
});

function read(o) { return o.f; }
function write(o, v) { o.f = v; return o.by; }
function check(tag) {
  for (let i = 0; i < 3; i++) {
    const got = write(object, i) + read(object);
    if (got !== tag + tag + i) {
      throw new Error(`got ${got}, want ${tag + tag + i}`);
    }
  }
}

function main() {
  // The cache only takes tenured functions and holders.
  gc();
  check("a");
  for (const tag of ["b", "c"]) {
    define(A.prototype, tag);
    minorgc();
    check(tag);
  }

  // Each change of a prototype gives the objects behind it new shapes, up to 5000 times. Then only
  // the first change of a chain does.
  gc();
  for (let n = 0; n < 6000; n++) {
    Object.setPrototypeOf(B.prototype, others[n % 2]);
    check(n % 2 ? "y" : "x");
  }
}
