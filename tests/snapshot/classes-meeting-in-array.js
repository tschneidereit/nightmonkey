// stats: 5 predicted-method site(s)
// Instances of two unrelated classes are in the same array. Check that the methods of both
// are still predicted where only instances of one class occur.
class List {
  constructor() { this.items = []; }
  add(x) { this.items.push(x); return this; }
  at(i) { return this.items[i]; }
}
class Cell {
  constructor(n) { this.n = n; }
  get() { return this.n; }
  set(n) { this.n = n; return this; }
}
globalThis.kept = null;
function sum(count) {
  const list = new List();
  let cell = null, r = 0;
  for (let i = 0; i < count; i++) list.add(cell = new Cell(i));
  for (let i = 0; i < count; i++) r += list.at(i).get();
  cell.set(r);
  kept = [cell, list];
  return r;
}

function main() {
  for (let i = 0; i < 20; i++) if (sum(20) !== 190) throw new Error("wrong sum");
  if (kept[0].get() !== 190 || kept[1].at(3).get() !== 3) throw new Error("wrong objects");
}
