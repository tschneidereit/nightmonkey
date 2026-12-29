// A named add at a site that sees objects of several shapes replays the
// transition from a table shared by all sites. It must still notice setters,
// read-only properties and objects that can't be extended.

function setKids(o, v) {
  o.children = v;
  return o;
}
var makers = [
  () => ({}), () => ({ a: 1 }), () => ({ a: 1, b: 2 }), () => ({ b: 1 }),
  () => ({ c: 0, d: 1, e: 2, f: 3, g: 4 }), () => ({ children: 0, z: 1 }),
];
function checkAll() {
  for (var i = 0; i < 60; i++) {
    var o = setKids(makers[i % 6](), i);
    assertEq(o.children, i);
    assertEq(Object.keys(o).length, [1, 2, 3, 2, 6, 2][i % 6]);
  }
}
checkAll();
gc();
checkAll();

var frozen = Object.freeze({ a: 1 });
setKids(frozen, 1);
assertEq("children" in frozen, false);

var log = [];
Object.defineProperty(Object.prototype, "children", {
  configurable: true, set(v) { log.push(v); }, get() { return "proto"; },
});
for (var i = 0; i < 12; i++) {
  assertEq(setKids(makers[i % 6](), i).children, i % 6 == 5 ? i : "proto");
}
assertEq(log.length, 10);
delete Object.prototype.children;
checkAll();
