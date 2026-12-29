// Compiled constructors add the fields that a class declares without a call per field. Check that
// a field is defined, not assigned, and initializers that change the object under construction.

function show(o) { return Object.entries(o).join(";"); }
function repeat(f, want) {
  for (let i = 0; i < 20; i++) assertEq(show(f(i)), want);
}

// The fields precede the constructor's own stores in the layout. `b` is defined twice.
class Order {
  a = 1;
  b = 5;
  b = this.a + this.b;
  constructor(z) { this.z = z; }
}
class Derived extends Order {
  w = 7;
  constructor(z) { super(z); this.y = z; }
  sum() { return this.b + this.z + this.w + this.y; }
}
repeat(() => new Derived(3), "a,1;b,6;z,3;w,7;y,3");
repeat(i => [new Derived(i).sum() - 2 * i], "0,13");

// Initializers whose closures use `this` have an environment.
class Closure {
  n = 0;
  get = () => this.n;
  constructor(n) { this.n = n; }
}
function closures() {
  const x = new Closure(1), y = new Closure(2);
  return [x.get(), y.get()];
}
repeat(closures, "0,1;1,2");

let step = 0;
class Environments {
  a = step;
  read = () => this.a;
  b = (step % 8 === 4 && gc(), [() => this.a + 1]);
  c = (() => { if (step % 9 === 4) throw this; return this.b[0](); })();
}
function environments() {
  let o;
  try { o = new Environments(); } catch (e) { o = e; }
  assertEq(o.read() + o.b[0](), 2 * step + 1);
  assertEq(o.c, step % 9 === 4 ? undefined : step + 1);
}
for (; step < 40; step++) environments();

// A setter of the field's name appears on the prototype chain.
class Defining { p = 1; q = 3; }
repeat(() => new Defining(), "p,1;q,3");
Object.defineProperty(Object.prototype, "q", { set(v) { throw v; }, configurable: true });
repeat(() => new Defining(), "p,1;q,3");
delete Object.prototype.q;

// An initializer changes the object under construction.
let action = () => {};
class Acting { a = 1; b = (action(this), 2); c = 3; }
repeat(() => new Acting(), "a,1;b,2;c,3");
action = o => { delete o.a; };
repeat(() => new Acting(), "b,2;c,3");

// The class word has bits for 16 fields.
class Many {
  a0 = 0; a1 = 1; a2 = 2; a3 = 3; a4 = 4; a5 = 5; a6 = 6; a7 = 7; a8 = 8;
  b0 = 9; b1 = 10; b2 = 11; b3 = 12; b4 = 13; b5 = 14; b6 = 15; b7 = 16; b8 = 17;
}
const numbers = Array.from({ length: 18 }, (_, i) => `${i},${i}`).join(";");
repeat(() => Object.values(new Many()), numbers);
