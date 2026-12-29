// A store to an element that was just loaded doesn't test the element again.
// The test must not be left out if something in between could have moved,
// removed or frozen the element.

function swap(a, i, j) {
  const t = a[i];
  a[i] = a[j];
  a[j] = t;
}
function between(a, i, f) {
  const v = a[i];
  f(a);
  a[i] = v + 1;
}
// The append can move the elements of `a`, which `b` may be.
function append(a, b, i) {
  const v = a[i];
  b[b.length] = v;
  a[i] = v * 2;
}
function holes(a, i) {
  const v = a[i];
  a[i] = v === undefined ? "hole" : v + 1;
}

function main() {
  const a = [1, 2, 3];
  for (let i = 0; i < 1000; i++) {
    swap(a, 0, 1);
    between(a, 2, () => {});
  }
  assertEq(a.join(), "1,2,1003");
  between(a, 2, a => { a.length = 2; });
  assertEq(a.length, 3);
  between(a, 1, a => { delete a[1]; });
  assertEq(a[1], 3);
  between(a, 0, a => { Object.freeze(a); });
  assertEq(a[0], 1);

  for (let n = 0; n < 100; n++) {
    const b = [n];
    for (let i = 0; i < 40; i++) append(b, b, i);
    assertEq(b[0], 2 * n);
    assertEq(b[40], n);
  }

  const sparse = [1, , 3];
  for (let i = 0; i < 90; i++) holes(sparse, i % 3);
  assertEq(sparse.join(), `31,hole${"1".repeat(29)},33`);
}

main();
