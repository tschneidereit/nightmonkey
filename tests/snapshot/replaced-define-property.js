// The program has replaced `Object.defineProperty` before the snapshot with a function that changes
// other properties. The runtime must not take it for the original, which only defines the given
// property and so keeps what is known about the types of the object's fields.

const define = Object.defineProperty;
// The analysis doesn't see the types of these values.
const odd = JSON.parse('{ "text": "text", "list": [1, 2, 3] }');
class Item {
  constructor(n) { this.n = n; this.label = "ab"; }
  sum() { return this.n + 1; }
  size() { return this.label.length; }
}
Object.defineProperty = Object.assign;
Reflect.defineProperty = o => { o.n = odd.text; return true; };
var counter = 1;

function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}
const read = o => o.sum() + "," + o.size();

function main() {
  for (let i = 0; i < 100; i++) {
    for (const key of [Symbol.iterator, "extra", "n"]) {
      const assigned = new Item(i), reflected = new Item(i), defined = new Item(i);
      Object.defineProperty(assigned, key, { n: odd.text, label: odd.list });
      same(read(assigned), "text1,3");
      Reflect.defineProperty(reflected, key, { value: i });
      same(read(reflected), "text1,2");
      define(defined, key, { value: odd.text });
      same(read(defined), key === "n" ? "text1,2" : i + 1 + ",2");
    }
    same(counter, i <= 50 ? 1 : "two");
    if (i === 50) {
      define(globalThis, "counter", { value: "two" });
    }
  }
}
