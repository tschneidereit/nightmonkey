// String constants and comparisons of them, with strings of every kind that have
// the same characters.
function kind(s) {
  switch (s) {
    case "": return 0;
    case "a": return 1;
    case "longer than an inline string can be": return 2;
    case "\u0100": return 3;
    default: return -1;
  }
}
function eq(a, b) { return [a === b, a == b, a !== b, a != b].join(); }
const yes = "true,true,false,false", no = "false,false,true,true";
const long = "longer than an inline string can be";

function check() {
  const rope = long.slice(0, 17) + long.slice(17);
  const dependent = ("x" + long + "x").slice(1, -1);
  assertEq([kind(""), kind("a!".charAt(0)), kind(rope), kind(dependent)].join(), "0,1,2,2");
  assertEq([kind(String.fromCharCode(256)), kind("b"), kind(undefined)].join(), "3,-1,-1");
  assertEq(eq("a", "b"), no);
  assertEq(eq(dependent, long), yes);

  // Identical bits are equal, unless they are those of NaN.
  const nan = NaN, sym = Symbol(), big = 12n, o = {};
  assertEq(eq(nan, nan), no);
  assertEq(eq(-0, 0), yes);
  assertEq([eq(1.5, 1.5), eq(sym, sym), eq(big, big), eq(o, o)].join(";"), [yes, yes, yes, yes].join(";"));
  assertEq([eq(sym, Symbol()), eq(big, 13n), eq(o, {})].join(";"), [no, no, no].join(";"));
  assertEq(eq(big, BigInt("12")), yes);
}
for (let i = 0; i < 40; i++) check();

// A concatenation doesn't change the constant it starts with.
function constant() { return "constant"; }
assertEq(constant() + "!", "constant!");
assertEq(constant().length, 8);
assertEq({ constant: 5 }[constant()], 5);
