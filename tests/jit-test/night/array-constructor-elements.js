// The arguments of `Array(a, b)` and `new Array(a, b)` are the elements. Their
// fields are read with the layout of the class that made them, also after an
// element was replaced by something else.

function Body(x, mass) {
  this.x = x;
  this.mass = mass;
}
function called() { return Array(new Body(0.5, 1), new Body(2, 3), new Body(-0, 4)); }
function constructed() { return new Array(new Body(0.5, 1), new Body(2, 3), new Body(-0, 4)); }
function step(bodies, dt) {
  for (var i = 0; i < bodies.length; i++) {
    var b = bodies[i];
    b.x += dt * b.mass;
  }
}
function sum(bodies) {
  var s = 0;
  for (var i = 0; i < bodies.length; i++) s += bodies[i].x * bodies[i].mass;
  return s;
}

for (var make of [called, constructed]) {
  var a = make();
  assertEq(Object.keys(a).join(), "0,1,2");
  for (var i = 0; i < 100; i++) step(a, 0.25);
  assertEq(sum(a), 25.5 + 77 * 3 + 100 * 4);
  a[1] = { mass: 2, x: 1 };
  assertEq(sum(a), 25.5 + 2 + 400);
  a[2] = { get x() { return 7; }, mass: "2" };
  assertEq(sum(a), 25.5 + 2 + 14);
  a[0] = 5;
  assertEq(sum(a), NaN);
}

// One argument is a length if it is a number.
function one(x) { return Array(x); }
for (var i = 0; i < 20; i++) {
  assertEq(one(3).length, 3);
  assertEq(0 in one(3), false);
  assertEq(one("3")[0], "3");
}

// The global can be replaced.
Array = function (a, b) { return { 0: "x", length: 1 }; };
assertEq(called()[0], "x");
assertEq(constructed()[0], "x");
