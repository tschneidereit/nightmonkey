// The runtime writes a short string and an int32 into one inline string. Other
// strings are left to the engine.

function left(s, i) { return s + i; }
function right(i, s) { return i + s; }
var ints = [0, 7, -10, 12345, 2147483647, -2147483648];
// One for each way of copying the characters, and the longest that is short.
var strings = [1, 2, 4, 8, 12, 13].map(n => "abcdefghijklm".slice(0, n));
var rope = "x".repeat(30);
rope += "y";
strings.push("", "\xff", "\u0100", rope, rope.substring(1, 8));
for (var round = 0; round < 20; round++) {
  for (var i of ints) {
    for (var s of strings) {
      assertEq(left(s, i), [s, i].join(""));
      assertEq(right(i, s), [i, s].join(""));
    }
  }
}
// The result can be used as a property key, and is kept by a GC.
var o = { a1: "one" };
assertEq(o[left("a", 1)], "one");
var kept = [];
for (var i = 0; i < 1000; i++) kept.push(left("k", i));
gc();
assertEq(kept[997], "k997");
