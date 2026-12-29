// `for-of` advances the iterators of arrays, strings and `arguments` without
// calling `next`. Check the steps, and the iterators that need the ordinary path.

function collect(iterable) {
  let out = [];
  for (let v of iterable) {
    out.push(v);
  }
  return JSON.stringify(out);
}
function withNext(next) {
  return { [Symbol.iterator]: () => Object.assign([1, 2].values(), { next }) };
}
function thrown(f) {
  try { f(); } catch (e) { return e.constructor; }
}
function* count(n) {
  for (let i = 0; i < n; i++) yield i;
}
function changed(a) {
  a = "a";
  delete arguments[1];
  return collect(arguments);
}
function shorter() {
  arguments.length = 1;
  return collect(arguments);
}

let other = newGlobal({ sameCompartmentAs: this }).eval("[1, 2]");
function steps() {
  assertEq(collect([1, , "x"]), '[1,null,"x"]');
  assertEq(collect(["a", "b"].entries()), '[[0,"a"],[1,"b"]]');
  assertEq(collect(["a", "b"].keys()), "[0,1]");
  assertEq(collect(new Uint8Array([1, 255])), "[1,255]");
  assertEq(collect("a\u{1F600}"), '["a","\u{1F600}"]');
  assertEq(collect(count(2)), "[0,1]");
  assertEq(collect(other), "[1,2]");
  assertEq(changed(1, 2), '["a",null]');
  assertEq(shorter(1, 2), "[1]");

  // A finished iterator stays finished.
  let a = [1, 2], it = a.values();
  for (let v of it) {
    if (v == 1) a.push(3);
  }
  assertEq(it.next().done, true);
  a.push(4);
  assertEq(collect(it), "[]");
}

function otherNext() {
  let { next } = [].values();
  assertEq(collect(withNext(next)), "[1,2]");
  assertEq(collect(withNext(next.bind([3].values()))), "[3]");
  for (let bad of [undefined, count(1).next, new Map().keys().next]) {
    assertEq(thrown(() => collect(withNext(bad))), TypeError);
  }
}

// The frames below and above a resumed generator are in its stack.
function* tracer() { yield new Error().stack; }
function consumer() {
  for (let stack of tracer()) return stack.split("\n").map(l => l.split("@")[0]).join();
}

for (let i = 0; i < 25; i++) {
  steps();
  otherNext();
  assertEq(consumer(), "tracer,consumer,,");
}

Array.prototype[1] = "proto";
assertEq(collect([1, , 3]), '[1,"proto",3]');
delete Array.prototype[1];

let proto = Object.getPrototypeOf([].values());
let { next } = proto, calls = 0;
proto.next = function () { calls++; return next.call(this); };
assertEq(collect([1, 2]), "[1,2]");
assertEq(calls, 3);
