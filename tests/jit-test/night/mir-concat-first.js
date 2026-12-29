// Additions that mostly concatenate test for strings first. The other operand
// types must still be added as the generic operator does.

var out = "";
function write(c) { out += c; }
function str(x) { return "" + x; }
function strR(x) { return x + ""; }
function add(a, b) { return a + b; }

for (var i = 0; i < 50; i++) {
  write("ab");
  assertEq(str("s" + i), "s" + i);
  assertEq(strR("s" + i), "s" + i);
  assertEq(add("k", "v" + i), "kv" + i);
}
assertEq(out, "ab".repeat(50));

var values = [
  [-0, "0"], [1.5, "1.5"], [NaN, "NaN"], [-2147483648, "-2147483648"], [true, "true"], [null, "null"],
  [undefined, "undefined"], [10n, "10"], ["", ""], [[1, 2], "1,2"], [{ valueOf() { return 7; } }, "7"],
];
for (var n = 0; n < 5; n++) {
  for (var [v, s] of values) {
    assertEq(str(v), s);
    assertEq(strR(v), s);
    assertEq(add("x", v), "x" + s);
    out = "o";
    write(v);
    assertEq(out, "o" + s);
  }
  assertEq(add(1, 2), 3);
  assertEq(add(1.5, 2), 3.5);
  assertEq(add(2147483647, 1), 2147483648);
  assertEq(add(undefined, 1), NaN);
  assertEq(add(2n, 3n), 5n);
  out = 1;
  write(2);
  assertEq(out, 3);
}
for (var f of [str, strR]) {
  var threw = false;
  try {
    f(Symbol("q"));
  } catch (e) {
    threw = e instanceof TypeError;
  }
  assertEq(threw, true);
}
// Two-byte strings, and results that are too long for a flat string.
assertEq(add("\u1234", "tail").charCodeAt(0), 0x1234);
assertEq(add("\u1234".repeat(40), "tail").slice(38), "\u1234\u1234tail");
