// An inlined call's guard remembers the shape of its callees, so that a new
// closure of the same function passes with a compare of its script. Another
// function of that shape, or another kind of callee, must not.

function sink() {
  var text = "";
  return { push(c) { text += c; }, done() { return text; } };
}
function counter() {
  var n = 0;
  return { push(c) { n++; }, done() { return n; } };
}
function flush(dest, chunks) {
  for (var i = 0; i < chunks.length; i++) {
    dest.push(chunks[i]);
  }
  return dest;
}
for (var i = 0; i < 60; i++) {
  assertEq(flush(sink(), ["a", i, "b"]).done(), "a" + i + "b");
  if (i % 20 == 19) {
    gc();
  }
}
for (var i = 0; i < 20; i++) {
  assertEq(flush(counter(), ["a", "b"]).done(), 2);
  assertEq(flush(sink(), ["a", "b"]).done(), "ab");
  assertEq(flush([], ["a", "b"]).join(), "a,b");
}
var calls = 0;
flush({ push: new Proxy(function () { calls++; }, {}) }, [1, 2]);
assertEq(calls, 2);
for (var bad of [{}, { push: {} }, { push: class {} }]) {
  var threw = false;
  try {
    flush(bad, [1]);
  } catch (e) {
    threw = e instanceof TypeError;
  }
  assertEq(threw, true);
}
