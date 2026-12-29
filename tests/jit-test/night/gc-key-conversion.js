// A keyed access converts its key by calling script that collects the nursery. The receiver and
// the value to store, both new, are used after that.

let garbage;
const key = name => ({
  toString() {
    minorgc();
    garbage = Array.from({ length: 200 }, (_, i) => ({ i, s: "x" + i }));
    return name;
  },
});
const [dataKey, getterKey, setterKey] = ["data", "getter", "setter"].map(key);
class C {
  constructor(id) { this.id = id; }
  get getter() { return this; }
  set setter(v) { this.saved = v; }
}
function store(o, k, v) { o[k] = v; }
function load(o, k) { return o[k]; }

for (let i = 0; i < 30; i++) {
  const o = {};
  store(o, dataKey, { v: i });
  assertEq(o.data.v, i);
  store(o, dataKey, "abc" + i + "def");
  assertEq(o.data, "abc" + i + "def");
  assertEq(load(new C(i), getterKey).id, i);
  const c = new C(i);
  store(c, setterKey, { v: i });
  assertEq(c.saved.v, i);
}
