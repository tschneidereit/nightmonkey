// Loops whose numbers leave int32 stay in compiled code: their variables hold
// doubles from the start, or they compute int32s modulo 2^32 if only that part of
// a result is used.

function interpreted(f) { return (0, eval)("(" + f + ")"); }
function check(f, ...args) {
  assertEq(f(...args), interpreted(f)(...args), `${f.name}(${args})`);
}

check(function sum(n) { var s = 0; for (var i = 0; i < n; i++) s += i * 4099; return s; }, 5000);
check(function lehmer(n) {
  var h = 42;
  for (var i = 0; i < n; i++) h = (h * 48271) % 2147483647;
  return h;
}, 5000);
// The products are inexact as doubles, so they can't be computed modulo 2^32.
check(function largeFactor(n) {
  var h = 1;
  for (var i = 0; i < n; i++) h = (h * 1103515245 + 12345) & 0x7fffffff;
  return h;
}, 5000);

// The analysis only sees terms that are integers. The exit at another one needs the
// exact value of a sum or product that was computed modulo 2^32.
class Term { constructor(x) { this.x = x; } }
function product(h, term) { return ((h + 2147483647) * 1021 + term.x) | 0; }
function throughLocal(h, term) {
  var t = h * 8191;
  t = t + term.x;
  return t ^ h;
}
// More terms than an exit recomputes.
function manyTerms(h, term) {
  return (h + 2147483647 + h + 2147483646 + h + 2147483645 + h + 2147483644 + h + 2147483643 + h +
          2147483642 + h + 2147483641 + h + 2147483640 + h + term.x) | 0;
}
const three = new Term(3);
for (let i = 0; i < 40; i++) {
  product(i, three);
  throughLocal(i, three);
  manyTerms(i, three);
}
// The analysis doesn't see these calls.
for (const name of ["product", "throughLocal", "manyTerms"]) {
  const f = (0, eval)(name);
  const make = (0, eval)("x => new Term(x)");
  for (const x of [3, 0.5, "3"]) check(f, 2000000011, make(x));
}

// A property that accumulates values, and one that is an index.
class Totals {
  sum = 0;
  position = 0;
  add(x) {
    this.sum += x;
    this.position += x;
    return [3, 5][this.position & 1];
  }
}
function total(x) {
  const t = new Totals();
  let last;
  for (let i = 0; i < 30; i++) last = t.add(x);
  return [t.sum, t.position, last].join();
}
for (let i = 0; i < 20; i++) {
  assertEq(total(1), "30,30,3");
  assertEq(total(2147483647), "64424509410,64424509410,3");
}

// The remainder of integers that aren't int32s, and of other numbers.
function mod(x, y) { return x % y; }
for (const [x, y] of [[2 ** 53 - 1, 1000], [-(2 ** 31), 2], [2 ** 60, 7], [7.5, 2]]) {
  check(mod, x, y);
}
