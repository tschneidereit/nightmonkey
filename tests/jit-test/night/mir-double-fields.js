// A double stored to a field that may hold one keeps its double tag, even if
// it is an integer. It is still the same number wherever it is used.

function Body(x, y) {
  this.x = x;
  this.y = y;
}
Body.prototype.scale = function (k) {
  this.x = this.x * k;
  this.y = this.y / k;
};

var table = ["e0", "e1", "e2", "e3", "e4"];
function uses(b) {
  var o = {};
  o[b.x] = 1;
  var out = [table[b.x], b.x | 0, b.x + "", b.x === 4, b.x == "4", Object.keys(o)[0]];
  switch (b.x) {
    case 4: out.push("four"); break;
    default: out.push("none");
  }
  out.push(new Map([[4, "m"]]).get(b.x), [4, 8].indexOf(b.x));
  return out.join();
}

// Comparisons of a number with a small constant.
function small(x) {
  return (x === 0 ? 1 : 0) + (x !== 1 ? 2 : 0) + (x === -128 ? 4 : 0) + (x === 127 ? 8 : 0);
}
function smallDouble(x) { return small(x * 0.5); }

function run() {
  for (var i = 0; i < 20; i++) {
    var b = new Body(2.5, 5);
    b.scale(1.6);
    assertEq(b.x, 4);
    assertEq(uses(b), "e4,4,4,true,true,4,four,m,0");
    b.scale(2);
    assertEq(uses(b), ",8,8,false,false,8,none,,1");
    b = new Body(-0.5, 1);
    b.scale(0);
    assertEq(b.x, -0);
    assertEq(b.y, Infinity);
    b.scale(NaN);
    assertEq(b.x, NaN);

    assertEq([0, -0, 2, 1, -256, 254, NaN].map(smallDouble).join(), "3,3,0,2,6,10,2");
    assertEq([0, 1, 2, 127, -128, "0", true, null].map(small).join(), "3,0,2,10,6,2,2,2");
  }
}
run();
