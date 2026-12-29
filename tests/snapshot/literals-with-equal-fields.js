// Object literals with the same fields in the same order share a layout, which only
// claims a type for a field if all of them have it. Check functions that get objects
// from several literals.

function check(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

class Result { constructor(i) { this.value = i; this.issues = []; } }
// Functions that make an object, and its `value`.
const makers = [
  [i => ({ value: i, issues: [] }), i => i],
  [i => ({ value: i + 0.5, issues: ["d"] }), i => i + 0.5],
  [i => ({ value: "s" + i, issues: null }), i => "s" + i],
  // Another order, more fields, an accessor and a class.
  [i => ({ issues: ["w"], value: i }), i => i],
  [i => ({ value: i, issues: [], extra: "e" }), i => i],
  [i => ({ get value() { return i * 2; }, issues: [] }), i => i * 2],
  [i => new Result(i), i => i],
];

function add(o) { return o.value + 1; }
function store(o, v) {
  o.value = v;
  return o.value;
}

// Functions in fields: each literal has its own.
const left = { run(x) { return x + 1; }, name: "left" };
const right = { run(x) { return x * 2; }, name: "right" };
function run(o, x) { return o.run(x); }

const early = makers.map(([make]) => make(1));
function main() {
  const [[ints], [doubles], [strings]] = makers;
  for (let i = 0; i < 40; i++) {
    for (const [make, value] of makers) check(add(make(i)), value(i) + 1);
    for (const v of [i, i + 0.25, "t"]) check(store(ints(i), v), v);
    check(run(left, i), i + 1);
    check(run(right, i), i * 2);
    check(early.map(add).join(), "2,2.5,s11,2,2,3,2");

    // Objects that change later.
    const o = ints(i);
    delete o.value;
    check(add(o), NaN);
    check(store(Object.freeze(doubles(i)), 1), i + 0.5);
    check(add(Object.defineProperty(strings(i), "value", { get: () => "defined" })), "defined1");
  }
}
