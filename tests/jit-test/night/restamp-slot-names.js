// An object stamped with a prefix of a layout's row must not be stamped with the full row
// if its slots hold other names, or reads return the wrong field.

// The rows are [a1], [a1, b1] and [a1, c1]. `setC1` puts `c1` in the slot that [a1, b1] has
// for `b1`.
function C1(a, c) { this.a1 = a; this.c1 = c; }
function setC1(o, v) { o.c1 = v; }
function T1(a, k, v) { this.a1 = a; this.init(k, v); }
T1.prototype.init = function (k, v) {
  if (k) { setC1(this, v); return; }
  this.b1 = 2.5;
};
function readB1(o) { return o.b1; }

// As above, with two added fields: `b2` is in the slot for `x2`, and `c2` is in its own.
function Y2(a, b, c) { this.a2 = a; this.b2 = b; this.c2 = c; }
function setB2C2(o, v) { o.b2 = v; o.c2 = 0.75; }
function T2(a, k, v) { this.a2 = a; this.init(k, v); }
T2.prototype.init = function (k, v) {
  if (k) { setB2C2(this, v); return; }
  this.x2 = 2.5;
  this.c2 = 3.5;
};
function readX2(o) { return o.x2; }

// The object is constructed with row [a4] and filled afterwards. `setX4` puts `x4` in the
// slot that [a4, b4, c4] has for `b4`.
function B4(a) { this.a4 = a; }
function S4(a, x, b, c) { this.a4 = a; this.x4 = x; this.b4 = b; this.c4 = c; }
function setX4(o, v) { o.x4 = v; }
function make4(a, k, v) {
  const o = new B4(a);
  if (k) setX4(o, v);
  o.b4 = 2.5;
  o.c4 = 3.5;
  return o;
}
function readB4(o) { return o.b4; }

for (let i = 0; i < 40; i++) {
  new C1(i, i + 0.5);
  new Y2(i, i + 0.5, i + 0.25);
  setX4(new S4(i, i + 0.5, i, i), 0.5);
  const other = i > 30;
  assertEq(readB1(new T1(i, other, 1234.5)), other ? undefined : 2.5);
  assertEq(readX2(new T2(i, other, 1234.5)), other ? undefined : 2.5);
  assertEq(readB4(make4(i, other, 1234.5)), 2.5);
}
