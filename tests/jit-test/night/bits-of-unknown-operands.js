// Bit operations and shifts with an operand of unknown type do ToInt32 of a
// number inline and leave everything else to the runtime.

function withConstants(o) {
  var x = o.v;
  return [x | 0, 0x1234 & x, x ^ -1, x << 3, -77 >> x, ~x, x >>> 0, x >>> 7].join();
}
function withDouble(o, d) {
  var x = o.v;
  d = d * 1.5;
  return [x | d, x << d, d >> x, x >>> d].join();
}
function bothUnknown(o, q) { return [o.v | q.v, o.v << q.v, o.v >>> q.v].join(); }

// Two values with the same ToInt32 give the same results.
function check(x, i) {
  assertEq(withConstants({ v: x }), withConstants({ v: i }));
  assertEq(withDouble({ v: x }, 2), withDouble({ v: i }, 2));
  assertEq(bothUnknown({ v: x }, { v: 2 ** 45 + 2 }), bothUnknown({ v: i }, { v: 2 }));
}
for (var round = 0; round < 20; round++) {
  assertEq(withConstants({ v: 5 }), "5,4,-6,40,-3,-6,5,0");
  assertEq(withDouble({ v: 5 }, 2), "7,40,0,0");
  assertEq(bothUnknown({ v: -5 }, { v: 2 }), "-5,-20,1073741822");
  check(-1.9, -1);
  check(2 ** 32 + 9.5, 9);
  // This one doesn't fit an int64.
  check(2 ** 64 + 2 ** 12, 4096);
  check(NaN, 0);
}

// Other values. Each operation converts the object once.
var conversions = 0;
check("12", 12);
withConstants({ v: { valueOf() { conversions++; return 1; } } });
assertEq(conversions, 8);
assertEq(bothUnknown({ v: 5 }, { v: 2.5 }), "7,20,1");
var error = null;
try { withConstants({ v: 1n }); } catch (e) { error = e; }
assertEq(error instanceof TypeError, true);

// The number isn't an int32 because its ToInt32 was taken.
function both(o) {
  var x = o.v, i = x | 0;
  return i + x;
}
for (var i = 0; i < 30; i++) assertEq(both({ v: i }), 2 * i);
assertEq(both({ v: 2 ** 32 + 1.5 }), 2 ** 32 + 2.5);
