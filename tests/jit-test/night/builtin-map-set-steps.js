// Compiled code advances the iterators of maps and sets itself, in loops and in
// `forEach`, which is inlined.

function loop(c) {
  let r = [];
  for (let k of c.keys()) r.push(k);
  for (let v of c.values()) r.push(v);
  for (let [k, v] of c.entries()) r.push(k + "=" + v);
  return r.join();
}
// This `forEach` must not leave compiled code between the reads of a key and a value.
function each(c) {
  let r = [], s = 0;
  c.forEach((v, k) => { s += k; r.push(k + "=" + v); });
  return r.join() + ":" + s;
}
function test() {
  for (let i = 0; i < 40; i++) {
    let map = new Map([[1, "a"], [2, "b"]]), set = new Set([1, "x"]);
    assertEq(loop(map), "1,2,a,b,1=a,2=b");
    assertEq(loop(set), "1,x,1,x,1=1,x=x");
    assertEq(each(map), "1=a,2=b:3");
    assertEq(each(new Set([3, 4])), "3=3,4=4:7");
    assertEq(loop(new Map()) + loop(new Set()), "");

    // Deleted entries at the start, in the middle and at the end.
    let holes = new Map([0, 1, 2, 3, 4, 5].map(k => [k, "v"]));
    for (let k of [0, 2, 3, 5]) holes.delete(k);
    assertEq(loop(holes), "1,4,v,v,1=v,4=v");
    assertEq(each(holes), "1=v,4=v:5");
  }
  let mixed = new Map([[1, 2], ["a", null], [undefined, 1.5]]);
  assertEq(each(mixed), "1=2,a=null,undefined=1.5:1aundefined");
}
test();

// The table changes during the iteration.
function changing(f) {
  let seen = [];
  let m = new Map([[0, 0], [1, 0], [2, 0]]);
  for (let [k] of m) {
    seen.push(k);
    f(m, k);
  }
  return seen.join();
}
// Each entry is a new array, which may outlive the loop.
function entries(m) {
  let r = [];
  for (let e of m) {
    e.push("x");
    r.push(e);
    minorgc();
  }
  return r.join("|");
}
for (let i = 0; i < 20; i++) {
  assertEq(changing((m, k) => { m.delete(k); }), "0,1,2");
  assertEq(changing((m, k) => { m.delete(k + 1); }), "0,2");
  assertEq(changing((m, k) => { if (k == 1) { m.clear(); m.set(7); } }), "0,1,7");
  assertEq(changing((m, k) => { if (k < 6) m.set(k + 3); }), "0,1,2,3,4,5,6,7,8");
  assertEq(entries(new Map([[1, {}], [2, "b"]])), "1,[object Object],x|2,b,x");
}

assertEq(each.call(null, { forEach: f => f("own", 1) }), "1=own:1");
