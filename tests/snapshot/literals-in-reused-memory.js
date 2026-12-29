// Empty literals are allocated where instances of a class were before a collection, and must not be
// taken for instances. The functions are called through `repeat`, so that the allocations aren't
// in a loop and use the shared functions (`night_new_object` and `night_new_array`).

class Instance {
  constructor(a) { this.x = a; this.y = 1; this.z = 2; this.w = 3; }
  getX() { return this.x; }
}
const getX = Instance.prototype.getX;
const kept = [];

function repeat(n, f) {
  if (n > 0) {
    repeat(n - 1, f);
    f(n - 1);
  }
}
const instance = i => { kept[i] = new Instance(i); };
const object = i => { kept[i] = {}; };
const array = i => { kept[i] = []; };
const check = (i, want) => {
  if (getX.call(kept[i]) !== want) {
    throw new Error(`object ${i}`);
  }
};

function main() {
  for (let round = 0; round < 10; round++) {
    for (const make of [instance, object, instance, array]) {
      minorgc();
      for (let i = 0; i < 20; i++) {
        repeat(200, make);
        repeat(200, i => check(i, make === instance ? i : undefined));
      }
      kept.fill(null);
    }
  }
}
