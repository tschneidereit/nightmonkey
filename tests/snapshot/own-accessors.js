// Objects of one shape can have different functions as their own accessors, and so can prototypes
// that `super` reads from. Check that each access calls the function of its own receiver, for
// objects of the snapshot and for others that the GC has moved out of the nursery.

function literal(n) {
  return { w: 0, get v() { return n; }, set v(x) { this.w = n + x; } };
}
function viaSuper(n) {
  class Base {
    w = 0;
    get v() { return n; }
    set v(x) { this.w = n + x; }
  }
  return new class extends Base {
    get v() { return super.v; }
    set v(x) { super.v = x; }
  }();
}
// Each of these functions has its own script.
const functions = [
  { get() { return 0; }, set(x) { this.w = x; } },
  { get() { return 1; }, set(x) { this.w = 1 + x; } },
];
function ofScripts(n) { return Object.defineProperty({ w: 0 }, "v", functions[n]); }

const makeAll = () => [literal, viaSuper, ofScripts].map(make => [make(0), make(1)]);
const early = makeAll();
function read(o) { return o.v; }
function write(o, x) { o.v = x; return o.w; }
function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${got}, want ${want}`);
  }
}

function main() {
  const late = makeAll();
  for (let round = 0; round < 5; round++) {
    for (const pair of [...early, ...late]) {
      for (let i = 0; i < 6; i++) {
        same(read(pair[i % 2]), i % 2);
        same(write(pair[i % 2], 10), i % 2 + 10);
      }
    }
    minorgc();
  }
}
