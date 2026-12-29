// A loop reads an element of an array in one inner loop and assigns the variable in
// another, so the array's guard can't move out of the outer loop. If it is moved, the
// script falls back to baseline, which `--strict-coverage` reports.

function sum(a, keep) {
  let s = 0;
  for (const x of a.slice(0, 2)) {
    for (let i = 0; i < 2; i++) {
      s = s * 10 + a[2];
    }
    for (const k of keep) {
      a = a.filter(y => y !== k);
    }
  }
  return s + ":" + a.length;
}

function test() {
  assertEq(sum([5, 6, 7, 8, 9], []), "7777:5");
  assertEq(sum([5, 6, 7, 8, 9], [5, 7]), "7799:3");
}
test();
