// Only the builtin arms of the property that a callee was read from are
// tried. Builtins under other names, and scripted functions under a builtin's
// name, are called all the same.

var o = {
  code: String.prototype.charCodeAt,
  root: Math.sqrt,
  add: Array.prototype.push,
  sqrt(x) { return "scripted " + x; },
  charCodeAt(x) { return "code " + x; },
};
var { max } = Math;
function natives(i) {
  return [o.code.call("abc", 1), o.root(16), max(2, i), Math.sqrt(4), "xyz".charCodeAt(2)].join();
}
function scripted(i) { return o.sqrt(i) + o.charCodeAt(i); }
function push(a) {
  a.add = o.add;
  a.add(5);
  a.push(6);
  return a.join();
}
for (var i = 0; i < 20; i++) {
  assertEq(natives(i), "98,4," + Math.max(2, i) + ",2,122");
  assertEq(scripted(i), "scripted " + i + "code " + i);
  assertEq(push([1, 2]), "1,2,5,6");
}
