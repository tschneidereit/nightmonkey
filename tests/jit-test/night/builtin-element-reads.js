// `if (k in O)` also reads the element for the read of `O[k]` that follows, in
// self-hosted array functions and in scripts. Everything that isn't a dense element
// takes the separate operations.

function each(a) {
  let r = [];
  Array.prototype.forEach.call(a, (x, i) => { r.push(i + ":" + x); });
  return r.join(" ");
}
// The callback changes the elements that come after.
function changing(f) {
  let a = [1, 2, 3, 4], seen = [];
  a.forEach((x, i) => { seen.push(x); if (i == 1) f(a); });
  return seen.join();
}
// A call between the test and the read.
function between(o, f) {
  let r = [];
  for (let k = 0; k < 3; k++) {
    if (k in o) {
      f(o, k);
      r.push(o[k]);
    }
  }
  return r.join();
}

for (let i = 0; i < 40; i++) {
  assertEq(each([1, , undefined]), "0:1 2:undefined");
  assertEq(each({ length: 3, 0: 1, 2: 3 }), "0:1 2:3");
  assertEq(each(new Int8Array([1, 2])), "0:1 1:2");
  assertEq(each("12"), "0:1 1:2");
  assertEq(changing(a => { delete a[2]; }), "1,2,4");
  assertEq(changing(a => { a.length = 2; }), "1,2");
  assertEq(changing(a => { a[2] = "new"; }), "1,2,new,4");
  assertEq(between([1, , 3], () => {}), "1,3");
  assertEq(between([1, 2, 3], (o, k) => { o[k] *= 2; }), "2,4,6");
  assertEq(between([1, 2, 3], (o, k) => { delete o[k]; }), ",,");
}

Array.prototype[1] = "inherited";
assertEq(each([1, , 3]), "0:1 1:inherited 2:3");
delete Array.prototype[1];

let gets = 0;
assertEq(each(Object.defineProperty([1, 2], 1, { get() { return ++gets; } })), "0:1 1:1");
assertEq(gets, 1);

// A proxy sees both operations.
let traps = [];
each(new Proxy([1, , 3], {
  has(t, k) { traps.push("has " + k); return k in t; },
  get(t, k) { traps.push("get " + k); return t[k]; },
}));
assertEq(traps.join(), "get length,has 0,get 0,has 1,has 2,get 2");
