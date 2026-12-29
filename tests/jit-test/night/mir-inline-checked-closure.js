// A function with a loop, inlined at a call that passes a closure, checks the closure once, before
// the loop. The callee may still replace it, and a GC may move it.

function replacing(a, f) {
  const r = [];
  for (let i = 0; i < a.length; i++) {
    r.push(f(a[i]));
    if (i === 1) f = x => "second" + x;
    if (i === 2) f = null;
  }
  return r.join();
}
function replaced(a) { return replacing(a, x => "first" + x); }

const a = [1, 2, 3];
function moving(k) {
  const held = { k };
  return a.map(x => {
    if (x === 2) minorgc();
    return x + held.k;
  }).join();
}

// A value of another type leaves optimized code in the closure and in the loop around it.
function each(a, f) {
  let r = 0;
  for (let i = 0; i < a.length; i++) {
    r += f(a[i]);
  }
  return r;
}
function changing(v) { return each([1, 2, v, 3], x => x); }

function errorOf(f) {
  try {
    return f();
  } catch (e) {
    return e.name;
  }
}
for (let i = 0; i < 20; i++) {
  assertEq(replaced([1, 2, 3]), "first1,first2,second3");
  assertEq(errorOf(() => replaced([1, 2, 3, 4])), "TypeError");
  assertEq(moving(i), [1 + i, 2 + i, 3 + i].join());
  assertEq(changing(5), 11);
  // Functions that a call can't enter directly.
  assertEq(errorOf(() => a.map(class {})), "TypeError");
  assertEq(a.map(function* (x) { yield x; })[1].next().value, 2);
}
assertEq(changing(JSON.parse('"s"')), "3s3");
