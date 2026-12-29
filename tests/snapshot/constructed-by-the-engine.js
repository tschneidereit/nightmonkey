// The engine creates `this` if code that isn't compiled calls a constructor that is, or if a
// native function does. The object then gets a layout like one that compiled code creates.

function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${got}, want ${want}`);
}

function Point(x, y) {
  this.x = x;
  this.y = y;
  this.sum = 0;
}
Point.prototype.add = function (n) { this.sum += this.x * n; return this.sum; };
class Shape {
  #secret = 5;
  sides = 0;
  constructor(name) { this.name = name; }
  describe() { return this.name + this.sides + this.#secret; }
}
class Square extends Shape {
  constructor(size) { super("square"); this.size = size; }
  area() { return this.size * this.size; }
}
// It has more fields than an object of the default size has slots for.
function Big(n) {
  this.a = n; this.b = n; this.c = n; this.d = n; this.e = n;
  this.f = n; this.g = n; this.h = n; this.i = 1;
}
Big.prototype.total = function () { return this.a + this.e + this.f + this.i; };

function main() {
  const make = (0, eval)("(function (F, a, b) { return new F(a, b); })");
  for (const how of [make, (F, a, b) => Reflect.construct(F, [a, b])]) {
    for (let i = 0; i < 20; i++) {
      const p = how(Point, i, 2);
      same(p.add(1), i);
      same(Object.keys(p).join(), "x,y,sum");
      const square = how(Square, i);
      same(square.describe(), "square05");
      same(square.area(), i * i);
      same(how(Big, i).total(), 3 * i + 1);
    }
    // A value of another type.
    same(how(Point, "s", 1).add(3), NaN);
  }
  // The prototype of `new.target` has another class.
  for (let i = 0; i < 20; i++) {
    same(Reflect.construct(Shape, ["n"], Square).describe(), "n05");
  }
  // A setter of the prototype takes the place of a field.
  let log = 0;
  Object.defineProperty(Point.prototype, "y", { set(v) { log = v; } });
  same(make(Point, 1, 8).add(2), 2);
  same(log, 8);
}
