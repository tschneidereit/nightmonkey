// A location that `promote` keeps in a register over a loop is written back when an operation that
// doesn't access it leaves the loop: when it throws, and when it changes an object's type.

// A product of a value of unknown type can throw.
function Acc() { this.total = 0; }
function multiply(acc, a) {
  let s = 0;
  for (let i = 0; i < a.length; i++) {
    acc.total = acc.total + 1;
    s = a[i] * 2 + s;
  }
  return s;
}
function run(a) {
  const acc = new Acc();
  try {
    multiply(acc, a);
  } catch (e) {
    return e.name + acc.total;
  }
  return acc.total;
}

// A store of another type than the field had so far.
function Box(v) { this.val = v; }
function stored(values) {
  let c = 0;
  function store(boxes) {
    for (let i = 0; i < values.length; i++) {
      c = c + 1;
      boxes[i].val = values[i];
    }
  }
  store(values.map((_, i) => new Box(i)));
  return c;
}

for (let k = 0; k < 20; k++) {
  assertEq(run([1, 2, "6", 7]), 4);
  assertEq(stored([1, 2, 3, 4]), 4);
}
assertEq(run([1, 2, Symbol(), 7]), "TypeError3");
assertEq(stored(JSON.parse('[1, "x", {"a": 1}, 4]')), 4);
