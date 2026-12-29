// A call site that calls a native function repeatedly calls it without the runtime's dispatch.
// The callee can change, throw, move, belong to another realm or call back into the site.

function call(f, a) { return f(a); }
function error(f) {
  try {
    f();
  } catch (e) {
    return e;
  }
}
const add = x => x + 1;

for (let i = 0; i < 20; i++) {
  assertEq(call(Math.abs, -i), i);
}
for (let i = 0; i < 20; i++) {
  assertEq(call(add, i), i + 1);
  assertEq(call(isNaN, i), false);
  assertEq(call(Math.abs, -i), i);
}

// Exceptions, and natives of another realm, which throw its errors.
const other = newGlobal({ sameCompartmentAs: this });
function decode(f, s) { return f(s); }
for (const realm of [globalThis, other]) {
  gc();
  for (let i = 0; i < 20; i++) {
    assertEq(decode(realm.decodeURIComponent, "%41"), "A");
    assertEq(error(() => decode(realm.decodeURIComponent, "%")) instanceof realm.URIError, true);
  }
}

// Callees that are new after each collection.
for (let i = 0; i < 40; i++) {
  const fresh = Math.abs.bind(null);
  assertEq(call(fresh, -i), i);
  assertEq(call(Math.abs, -i), i);
  if (i % 8 === 3) {
    minorgc();
  } else if (i % 8 === 7) {
    gc();
  }
}

// A native that calls back, reenters the site and collects garbage.
function sort(a, f) { return a.sort(f); }
for (let i = 0; i < 20; i++) {
  const sorted = sort([3, 1, 2], (x, y) => {
    if (i === 10) {
      gc();
    }
    return sort([y, x], (a, b) => b - a)[0] === x ? 1 : -1;
  });
  assertEq(sorted.join(), "1,2,3");
}
