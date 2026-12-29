// Code that continues in baseline after an exit stores through the shared cache. Check that
// optimized code reads the stored value correctly if it isn't of the type that the class
// predicts, and that setters, frozen objects and objects of other classes are respected.

const lazy = { get one() { return 1; } };
class Item {
  constructor(n) { this.n = n; this.label = "ab"; this.next = null; }
  sum() { return this.n + 1; }
  size() { return this.label.length; }
  after() { return this.next === null ? 0 : this.next.n; }
}
class Sub extends Item {
  constructor(n) { super(n); this.extra = n; }
}
class Other {
  constructor() { this.label = 1; this.n = "n"; this.next = 2; }
  sum() { return this.n + 1; }
  size() { return this.label + 1; }
  after() { return this.next * 2; }
}
// Optimized code leaves at the read of a getter with a computed name.
function store(o, key, n, label, next) {
  lazy[key];
  o.n = n;
  o.label = label;
  o.next = next;
  return [o.sum(), o.size(), o.after()].join();
}

// The analysis doesn't see the types of these values.
const odd = JSON.parse('{ "one": "1", "list": [1, 2], "half": 0.5, "nothing": null, "n": { "n": "n" } }');
const old = new Item(7);
for (let i = 0; i < 40; i++) {
  assertEq(store(new Item(i), "one", i + 1, "abc", null), i + 2 + ",3,0");
  assertEq(store(new Sub(i), "one", i + 1, "abc", new Item(i)), i + 2 + ",3," + i);
  assertEq(store(new Other(), "one", "x", 5, 6), "x1,6,12");
  // The same shapes with values of other types.
  assertEq(store(new Item(i), "one", odd.one, odd.list, null), "11,2,0");
  assertEq(store(new Sub(i), "one", odd.half, "", odd.n), "1.5,0,n");
  assertEq(store(new Sub(i), "one", odd.nothing, "", null), "1,0,0");
  assertEq(store(new Other(), "one", odd.half, odd.one, odd.one), "1.5,11,2");
  assertEq(store(old, "one", i % 3 ? i : odd.one, "k", null), (i % 3 ? i + 1 : "11") + ",1,0");

  let set;
  const item = new Item(i);
  Object.defineProperty(item, "n", { get() { return "got"; }, set(v) { set = v; } });
  assertEq(store(item, "one", i, "abc", null), "got1,3,0");
  assertEq(set, i);
  assertEq(store(Object.freeze(new Item(i)), "one", 7, 7, 7), i + 1 + ",2,0");
}
