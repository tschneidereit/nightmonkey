// An object literal that a loop passes on is made on the way into the loop. The
// loop's preheader moves with it, or the function falls back to baseline, which
// `--strict-coverage` reports.

function Repeat(p) {
  for (var i = 0; i < 2; i++) {
    this.h = p;
  }
}
function intoInlined(x) { return new Repeat({ a: x }).h.a; }

function nested(q, n) {
  var o = { a: n, n: 0 }, s = 0;
  for (var j = 0; j < 2; j++) {
    for (var i = 0; i < n; i++) {
      s += q.x;
      q.o = o;
    }
    o = { a: s, n: j };
  }
  return s + o.a + q.o.a;
}
function maybeBefore(q, n) {
  var o = [n, 1], s = 0;
  if (n > 3) {
    q.o = o;
  }
  for (var i = 0; i < n; i++) {
    s += q.x + o[1];
  }
  return s + "," + o;
}

for (let i = 0; i < 40; i++) {
  let n = 1 + i % 5;
  assertEq(intoInlined(i), i);
  assertEq(nested({ x: 2, o: null }, n), 10 * n);
  assertEq(maybeBefore({ x: 2, o: null }, n), 3 * n + "," + n + ",1");
  // This leaves the loops at their headers, where the literal is part of the state.
  assertEq(nested({ x: 0.5, o: null }, 2), 5);
  assertEq(maybeBefore({ x: 0.5, o: null }, 4), "6,4,1");
}
