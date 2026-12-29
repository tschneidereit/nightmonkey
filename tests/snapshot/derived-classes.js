// `new` of a derived class inlines the constructors of the class and of its parents. Check the
// state of `this` around the `super` call, and that the code notices another parent.

function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}
function errorOf(f) {
  try { f(); } catch (e) { return e.name; }
}

class Base { constructor(a) { this.a = a; } }
class Two extends Base { constructor(a, b) { super(a); this.b = b; } }
class Implicit extends Two { #p = 3; c = this.b + this.#p; }
class Branches extends Base {
  constructor(a) {
    if (a % 2 === 0) {
      super(a);
    } else {
      super(-a);
      this.odd = true;
    }
    this.z = a;
  }
}
class CallsTwice extends Base { constructor(a) { super(a); super(a); } }
// The check of `new.target` gives it a type that names the class. A call must throw all the same.
class CallsTarget extends Base {
  constructor(a) {
    super(a);
    const self = new.target;
    self(a);
  }
}
// The parent's constructor leaves an object to which no field can be added.
class Freezes { constructor(a) { this.a = a; if (a % 2) Object.freeze(this); } }
class OfFrozen extends Freezes { constructor(a) { super(a); this.z = a; } }

class Other { constructor(a) { this.o = a; this.p = a; } }
class Moves extends Base { constructor(a) { super(a); this.z = a; } }
function checkMoves(want) {
  for (let i = 0; i < 20; i++) same(Object.keys(new Moves(i)).join(), want);
}

function main() {
  for (let i = 0; i < 20; i++) {
    const odd = i % 2 === 1;
    same(JSON.stringify(new Implicit(i, 1)), `{"a":${i},"b":1,"c":4}`);
    const branches = odd ? `{"a":${-i},"odd":true,"z":${i}}` : `{"a":${i},"z":${i}}`;
    same(JSON.stringify(new Branches(i)), branches);
    same(errorOf(() => new CallsTwice(i)), "ReferenceError");
    same(errorOf(() => new CallsTarget(i)), "TypeError");
    same(errorOf(() => new OfFrozen(i)), odd ? "TypeError" : undefined);
  }
  checkMoves("a,z");
  Object.setPrototypeOf(Moves, Other);
  checkMoves("o,p,z");
  Object.setPrototypeOf(Moves, null);
  same(errorOf(() => new Moves(1)), "TypeError");
}
