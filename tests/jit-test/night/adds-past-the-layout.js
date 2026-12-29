// Properties added after construction, in different orders and under names that only
// some instances get. The object's own fields must still be read from their slots.

function Info(color) { this.color = color; }
Info.prototype = { shape: null, position: null, distance: null, hits: 0 };

function near(i) {
  const o = new Info(i);
  o.shape = "s" + i;
  o.position = i + 0.5;
  o.distance = i;
  return o;
}
function far(i) {
  const o = new Info(i);
  o.distance = 2000;
  return o;
}
function odd(i) {
  const o = new Info(i);
  o.position = i;
  o.shape = i * 2;
  return o;
}
// These see objects of several shapes, in which `hits` and `shape` have different slots.
function finish(o, n) { o.hits = n; return o; }
function shapeOf(o) { return o.shape; }
function show(o) { return Object.keys(o).map(k => k + "=" + o[k]).join(); }

for (let i = 0; i < 40; i++) {
  const all = [near, far, odd].map(make => finish(make(i), i & 3));
  if (i === 20) gc();
  assertEq(show(all[0]), `color=${i},shape=s${i},position=${i + 0.5},distance=${i},hits=${i & 3}`);
  assertEq(show(all[1]), `color=${i},distance=2000,hits=${i & 3}`);
  assertEq(show(all[2]), `color=${i},position=${i},shape=${i * 2},hits=${i & 3}`);
  assertEq(all.map(shapeOf).join(), `s${i},,${i * 2}`);
  all[1].shape = "late";
  assertEq(show(all[1]), `color=${i},distance=2000,hits=${i & 3},shape=late`);
  assertEq(shapeOf(all[1]), "late");
}

// A setter that appears on any object of the prototype chain is called.
function add(o, v) { o.late = v; return o; }
for (const depth of [0, 1, 5]) {
  const protos = [{}];
  for (let i = 0; i < depth; i++) protos.unshift(Object.create(protos[0]));
  for (const p of protos) {
    for (let i = 0; i < 10; i++) assertEq(show(add(Object.create(protos[0]), i)), "late=" + i);
    let got = null;
    Object.defineProperty(p, "late", { set(v) { got = v; }, configurable: true });
    assertEq(show(add(Object.create(protos[0]), 7)), "");
    assertEq(got, 7);
    delete p.late;
  }
}
