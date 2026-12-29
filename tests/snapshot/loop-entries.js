// The compiler can enter `main` at each of its loops. A function whose loops
// have several entries compiles in reasonable time and memory, and its values
// are right after entering any of them.

function main() {
  var values = [0, -0, -7, 0.5, 2147483647, NaN, "3", true, null, undefined];
  var binary = [
    function add(a, b) { return a + b; },
    function mul(a, b) { return a * b; },
    function xor(a, b) { return a ^ b; },
    function lt(a, b) { return a < b; },
  ];
  var unary = [
    function inc(a) { return ++a; },
    function neg(a) { return -a; },
    function not(a) { return ~a; },
  ];

  var want = [];
  for (var f of binary) for (var a of values) for (var b of values) want.push(f(a, b));
  for (var f of unary) for (var a of values) want.push(f(a));
  for (var n = 0; n < 40; n++) {
    var k = 0;
    for (var f of binary) for (var a of values) for (var b of values) {
      var r = f(a, b);
      if (!Object.is(r, want[k])) throw new Error(`${f.name}(${a}, ${b}) = ${r}, want ${want[k]}`);
      k++;
    }
    for (var f of unary) for (var a of values) {
      var r = f(a);
      if (!Object.is(r, want[k])) throw new Error(`${f.name}(${a}) = ${r}, want ${want[k]}`);
      k++;
    }
  }
}
