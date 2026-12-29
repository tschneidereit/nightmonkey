// Element accesses and `length` reads that the analysis only sees arrays at,
// of unrelated origins, and then other receivers at the same sites.

function Node(chunks) { this.chunks = chunks; }
function walk(chunks) {
  var s = "", list = new Node(chunks).chunks;
  for (var i = 0; i < list.length - 1; i++) {
    s += list[i];
  }
  if (i < list.length) {
    s += list[i] + ".";
  }
  return s;
}
function last(a) { return a[a.length - 1]; }
function fill(a, v) {
  for (var i = 0; i < a.length; i++) {
    a[i] = v;
  }
  return a.join();
}

var made = [
  () => ["a", "b", "c"],
  () => "a,b,c".split(","),
  () => { var a = []; a.push("a", "b", "c"); return a; },
  () => Array.from(["a", "b", "c"]),
];
for (var i = 0; i < 40; i++) {
  var a = made[i % 4]();
  assertEq(walk(a), "abc.");
  assertEq(last(a), "c");
  assertEq(fill(a, i), [i, i, i].join());
}
assertEq(walk([]), "");
assertEq(last([]), undefined);
assertEq(last([1, , 3, ,]), undefined);

// Not arrays.
var log = [];
var proxy = new Proxy(["p", "q"], { get(t, k) { log.push(k); return t[k]; } });
for (var k = 0; k < 10; k++) {
  assertEq(walk("xyz"), "xyz.");
  assertEq(walk({ get length() { return 2; }, 0: 1, get 1() { return 2; } }), "12.");
  assertEq(walk(new Uint8Array([4, 5, 6])), "456.");
  assertEq(walk((function () { return arguments; })(7, 8)), "78.");
  log.length = 0;
  assertEq(walk(proxy), "pq.");
  assertEq(log.join(), "length,0,length,length,1");
  assertEq(last({ length: 4294967296, 4294967295: "big" }), "big");
}
