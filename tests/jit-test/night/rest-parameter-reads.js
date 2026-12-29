// Compiled code doesn't make the array of a rest parameter that is only used for its
// length and elements. An exit makes the array for baseline to continue with.

function lengthAfter(a, b, ...r) { return r.length; }
function at(i, ...r) { return r[i]; }
// The loop exits in the middle, with the array in use.
function exits(...r) {
  let s = 0x7ffffff0;
  for (let i = 0; i < r.length; i++) s = (s + r[i]) - 1;
  return s + ":" + r[0] + ":" + r.length;
}
// Uses that need the array.
function writes(...r) { r[0] = 5; return r[0] + r.length; }
function assigns(...r) { r = [r.length, 7]; return r[0] + r[1]; }
function closes(...r) { return () => r.length + r[0]; }
// Elements that only the frame holds survive collections.
function holds(...r) {
  let n = 0;
  for (let i = 0; i < r.length; i++) {
    if (i == 1) minorgc();
    n += r[i].v;
  }
  return n;
}

Array.prototype[7] = "proto";
for (let i = 0; i < 60; i++) {
  assertEq(lengthAfter(), 0);
  assertEq(lengthAfter(1, 2, 3), 1);
  assertEq(lengthAfter.apply(null, new Array(i)), Math.max(i - 2, 0));

  assertEq(at(1, 0, i), i);
  assertEq(at(7, 1), "proto");
  assertEq(at(-1, 1), undefined);
  assertEq(at("1", 1, i), i);

  assertEq(exits(1, 1000), `${0x7ffffff0 + 999}:1:2`);
  assertEq(exits(i, 0.5), `${0x7ffffff0 + i - 1.5}:${i}:2`);

  assertEq(writes(1, 2), 7);
  assertEq(assigns(1, 2, 3), 10);
  assertEq(closes(i, 1)(), i + 2);
  assertEq(holds({ v: i }, { v: 1 }, { v: 2 }), i + 3);
}
