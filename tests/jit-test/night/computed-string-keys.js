// Element accesses by computed strings use the string's atom, which the runtime
// remembers by the string's address. The address can get another string after a
// GC, and the objects can change between accesses by the same key.

// Strings that aren't atoms. The same ones are used as keys again.
let keys = Array.from({ length: 8 }, (_, i) => "k" + i);
function read(o, i) { return o[keys[i]]; }
function write(o, i, v) { o[keys[i]] = v; }
function make() {
  let o = {};
  for (let i = 0; i < 8; i++) write(o, i, i);
  return o;
}

// Strings that die give their address to others with other contents.
function readNew(o, i) { return o["k" + i]; }
let o = make();
for (let round = 0; round < 20; round++) {
  for (let i = 0; i < 40; i++) {
    let j = (i * 5 + round) & 7;
    assertEq(readNew(o, j), j);
    assertEq(read(o, i & 7), i & 7);
  }
  keys = keys.map(k => ("_" + k).slice(1));
  if (round & 1) minorgc();
}

// Changes of the object under a key that is remembered.
delete o.k3;
assertEq(read(o, 3), undefined);
write(o, 3, "own");
assertEq(o.k3, "own");
Object.defineProperty(o, "k1", { get() { return "getter"; }, set(v) { this.seen = v; } });
assertEq(read(o, 1), "getter");
write(o, 1, 5);
assertEq(o.seen, 5);
Object.freeze(o);
write(o, 4, "no");
assertEq(read(o, 4), 4);

// Strings that are indices, and those for which a typed array has no property.
let array = [10, 11, 12], typed = new Uint8Array(3);
Uint8Array.prototype["-1"] = "unreachable";
for (let i = 0; i < 40; i++) {
  assertEq(array["" + (i % 3)], 10 + i % 3);
  assertEq(typed["-" + 1], undefined);
}

// Compiled code must notice that a global variable or a field has a value of
// another type.
var k1 = 1;
function readGlobal() { return k1 + 1; }
class Point {
  constructor() { this.k0 = 1; this.k1 = 2; }
  sum() { return this.k0 + this.k1; }
}
let point = new Point;
for (let i = 0; i < 40; i++) {
  assertEq(readGlobal(), 2);
  assertEq(point.sum(), 3);
}
write(globalThis, 1, "s");
write(point, 1, "s");
assertEq(readGlobal(), "s1");
assertEq(point.sum(), "1s");
