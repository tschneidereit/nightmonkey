// The parameters of callbacks of array builtins, and the variables of `for-of`
// loops, are compiled for the types of the array's elements. Other values must
// still work.

class Item {
  constructor(price) { this.price = price; }
  total(n) { return this.price * n; }
}
class Other {
  constructor(price) { this.name = "other"; this.price = price; }
  total(n) { return "other" + n; }
}

function viaCallbacks(a) {
  let r = [];
  a.forEach(x => { r.push(x.total(2)); });
  return r.join() + "|" + a.map(x => x.price).join();
}
function viaLoop(a) {
  let r = [];
  for (let x of a) r.push(x.total(2));
  return r.join();
}
function viaMap(m) {
  let r = [];
  m.forEach((v, k) => { r.push(k + ":" + v.total(2)); });
  return r.join();
}
// The accumulator of `reduce` is the initial value, an element or a result.
function sum(a) { return a.reduce((s, x) => s + x.total(2), 0); }
function best(a) { return a.reduce((m, x) => x.price > m.price ? x : m).price; }
function product(a) {
  let s = 0;
  a.forEach((x, i) => { s += x * i; });
  return s;
}

let items = [new Item(5), new Item(6)];
let map = new Map([[1, items[0]]]);
for (let i = 0; i < 50; i++) {
  assertEq(viaCallbacks(items), "10,12|5,6");
  assertEq(viaLoop(items), "10,12");
  assertEq(viaMap(map), "1:10");
  assertEq(sum(items), 22);
  assertEq(best(items), 6);
  assertEq(product([1, 2, 3]), 8);
}

items.push(new Other("p"));
assertEq(viaCallbacks(items), "10,12,other2|5,6,p");
assertEq(viaLoop(items), "10,12,other2");
assertEq(viaLoop(new Set(items)), "10,12,other2");
map.set("k", new Other(4));
assertEq(viaMap(map), "1:10,k:other2");
assertEq(sum(items), "22other2");
assertEq(best([new Item(5), { name: "own", price: 6 }]), 6);
assertEq(product([1.5, "2", 2147483647]), 4294967296);
