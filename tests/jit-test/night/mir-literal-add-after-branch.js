// Properties that an object literal defines after a branch are added one by
// one, through the site's cached transition. The transition must not be
// replayed for an object whose predicted layout the add contradicts.

function element(type, props) {
  var ref = props.ref;
  return { kind: 1, type, ref: ref !== undefined ? ref : null, props };
}
// The same names in another order.
function shuffled(b, v) {
  var o = b ? { x: v, y: b ? 1 : 2, z: 3 } : { z: 3, y: b ? 1 : 2, x: v };
  return o.x * 100 + o.y * 10 + o.z;
}
function optional(b, v) {
  var o = { a: v, b: b ? v : -v };
  if (b) {
    o.c = v;
  }
  o.d = b ? 1 : 2;
  return o;
}
// A class field initializer adds to a `this` with a predicted layout.
class C {
  f = this.pick ? 1 : 2;
  constructor(a) { this.a = a; }
  sum() { return this.a + this.f; }
}

for (var i = 0; i < 100; i++) {
  var even = i % 2 == 0;
  assertEq(JSON.stringify(element("t", even ? {} : { ref: i })),
           even ? `{"kind":1,"type":"t","ref":null,"props":{}}`
                : `{"kind":1,"type":"t","ref":${i},"props":{"ref":${i}}}`);
  assertEq(shuffled(even, i), i * 100 + (even ? 13 : 23));
  assertEq(JSON.stringify(optional(even, i)),
           even ? `{"a":${i},"b":${i},"c":${i},"d":1}` : `{"a":${i},"b":${-i},"d":2}`);
  assertEq(new C(i).sum(), i + 2);
  if (i % 40 == 39) {
    gc();
  }
}
