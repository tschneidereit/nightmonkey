// A string switch with eight cases or more branches on the length first. The cases
// of one length keep their order, and every other string takes the default.

var hits = 0;
function sw(s) {
  switch (s) {
    case "className": return 1;
    case "id": return 2;
    case "dir": return 3;
    case "rel": return 4;
    case "id": return 5;
    case "": return 6;
    case "\u1234\u1234": return 7;
    case "x": hits++;
    case "tabIndex": return 8;
    case "rex": return 9;
    default: return 0;
  }
}
var cases = {
  className: 1, id: 2, dir: 3, rel: 4, "": 6, "\u1234\u1234": 7, x: 8, tabIndex: 8, rex: 9,
  ref: 0, y: 0, unknown: 0, ["l".repeat(100)]: 0,
};
for (var i = 0; i < 20; i++) {
  for (var k in cases) {
    assertEq(sw(k), cases[k]);
    // The same characters in a string that isn't an atom, and in a rope.
    assertEq(sw(("_" + k).slice(1)), cases[k]);
    assertEq(sw(k.slice(0, 1) + k.slice(1)), cases[k]);
    assertEq(sw(new String(k)), 0);
  }
}
assertEq(hits, 60);
for (var v of [undefined, null, 0, 1.5, Symbol("id"), ["id"], 2n]) {
  assertEq(sw(v), 0);
}
