// A read of a path of properties from a global, such as `A.b.value`, takes its value from a cell.
// The runtime fills the cell if nothing on the path changes in 100 reads. A change of the global or
// of an object on the path must empty it, also after a major GC.

var A;
// Paths through object literals with properties have no cell, so these start empty.
function tree(value) {
  const root = {};
  root.b = {};
  root.b.value = value;
  return root;
}
const read = () => A.b.value;
function repeat(f, want) {
  for (let i = 0; i < 210; i++) {
    assertEq(f(), want);
  }
}

const changes = [
  () => { A.b.value = "new"; },
  () => { A.b = tree("new").b; },
  () => { A = tree("new"); },
  () => { evaluate("A = tree('new')"); },
];
for (const collect of [() => {}, gc]) {
  for (const change of changes) {
    A = tree("old");
    minorgc();
    repeat(read, "old");
    collect();
    repeat(read, "old");
    change();
    assertEq(read(), "new");
  }
}

// Stores to a property that isn't constant are cached by shape again. They must not leave an old
// value in the property's cell.
var Counts = {};
Counts.step = 2;
Counts.total = 0;
const step = () => Counts.step;
const total = () => Counts.total;
minorgc();
repeat(step, 2);
repeat(total, 0);
for (let i = 1; i < 300; i++) {
  Counts.total += Counts.step;
  assertEq(total(), 2 * i);
}
repeat(total, 598);
Counts.total = 1;
assertEq(total(), 1);
