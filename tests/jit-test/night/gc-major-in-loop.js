// A loop that only allocates in the nursery must still start major GCs. Otherwise, the promoted
// objects are never freed.

const live = new Array(50000);
function allocate() {
  for (let i = 0; i < live.length; i++) {
    live[i] = { a: { b: { c: [i, i + 1, i + 2] } } };
  }
}

const before = gcparam("majorGCNumber");
for (let i = 0; i < 40 && gcparam("majorGCNumber") === before; i++) {
  allocate();
}
assertEq(gcparam("majorGCNumber") > before, true);
