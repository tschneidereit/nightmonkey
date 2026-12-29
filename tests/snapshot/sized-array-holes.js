// A hash table's `Array(n)` has holes, so `entry.next = table[i]` stores `undefined` or
// an entry. Check fields that are filled from such arrays, and what reads them.

class Entry {
  constructor(key) { this.key = key; this.next = null; }
}
class Table {
  constructor(n) { this.buckets = new Array(n); }
  put(key) {
    const i = key & (this.buckets.length - 1);
    const entry = new Entry(key);
    entry.next = this.buckets[i];
    this.buckets[i] = entry;
  }
  sum() {
    let keys = 0, ends = 0;
    for (let i = 0; i < this.buckets.length; i++) {
      for (let e = this.buckets[i]; e; e = e.next) {
        keys += e.key;
        if (e.next === undefined) ends++;
      }
    }
    return keys + "," + ends;
  }
}
class Slot { constructor(a, i) { this.v = null; this.v = a[i]; } }

function sums(n) {
  const t = new Table(16);
  for (let i = 0; i < n; i++) t.put(i);
  return t.sum();
}
const early = sums(10);

function main() {
  if (early !== "45,10") throw new Error(early);
  for (let r = 0; r < 20; r++) {
    const s = sums(200);
    if (s !== "19900,16") throw new Error(s);
  }
  // Other elements than objects, and holes that a prototype fills.
  const o = {}, arrays = [new Array(3), [o, , 1], Array(3).fill(o), new Array("x"), [1.5, 2]];
  for (let r = 0; r < 60; r++) {
    if (r === 40) Array.prototype[1] = "filled";
    for (const a of arrays) {
      for (let i = 0; i < 3; i++) {
        const v = new Slot(a, i).v;
        if (!Object.is(v, a[i])) throw new Error(`${String(v)} at ${i}`);
      }
    }
  }
}
