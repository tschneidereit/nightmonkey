// A guard that fails before a loop leaves the optimized code. The loop enters it
// again at its first iteration, with the values that the frame has then.

function sum(o, a) {
  var scale = o.scale;
  if (scale === undefined) {
    scale = 0.5;
  }
  var s = 0, last;
  for (var i = 0; i < a.length; i++) {
    s += a[i] * scale;
    last = a[i];
  }
  return s + ":" + last;
}
// The loop refuses a frame in which `k` is a string.
function refused(o, n) {
  var k = o.k, r = "";
  for (var i = 0; i < n; i++) {
    r += k + i;
    k = i;
  }
  return r;
}
// An exit in the first loop doesn't keep the second one from being entered.
function several(a, b) {
  var s = 0;
  for (var i = 0; i < 40; i++) s += a[i];
  for (var j = 0; j < 40; j++) {
    if (j == 7) s += b.x;
    s ^= j;
  }
  return s;
}
function* yields(o, n) {
  var c = o.c;
  for (var i = 0; i < n; i++) yield c + i;
}

var numbers = Array.from({ length: 40 }, (_, i) => i);
var halves = numbers.map(v => v + 0.25);
for (var i = 0; i < 20; i++) {
  assertEq(sum({ scale: 2 }, numbers), "1560:39");
  assertEq(sum({}, numbers), "390:39");
  assertEq(refused({ k: 1 }, 5), "11357");
  assertEq(refused({ k: "x" }, 3), "x013");
  assertEq(several(numbers, { x: 1 }), 779);
  assertEq(several(halves, { x: 0.5 }), 790);
  assertEq([...yields({ c: 1 }, 4)].join(), "1,2,3,4");
  assertEq([...yields({}, 2)].join(), "NaN,NaN");
}
