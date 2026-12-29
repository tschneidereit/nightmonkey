// Objects in the snapshot keep their predicted field types if a field holds a value that the
// analysis has no model of, such as a `Map`, a rope or a BigInt.
// stats: 5 with TYPES

class Box {
  constructor(value) { this.count = 1; this.value = value; }
  add(n) { this.count += n; return this.count; }
}
class Name {
  constructor(text) { this.text = text; this.length = text.length; }
  size() { return this.text.length + this.length; }
}
class Big {
  constructor(n) { this.n = n; this.calls = 0; }
  next() { this.calls++; return this.n + 1n; }
}
const values = [new Map([[1, 2]]), new Date(0), new Proxy({}, {})];
const boxes = values.map(o => new Box(o));
let rope = "0123456789abcdef";
rope += boxes.length + "0123456789abcdef";
const name = new Name(rope);
const big = new Big(1n << 70n);

function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}
function main() {
  // The class predicts an object, because `main` makes one too.
  same(new Box(new Map()).add(1), 2);
  for (let round = 1; round <= 20; round++) {
    boxes.forEach((box, i) => {
      same(box.add(1), round + 1);
      same(box.value, values[i]);
    });
    same(name.size(), 66);
    same(big.next(), (1n << 70n) + 1n);
  }
  boxes[0].count = "many";
  same(boxes[0].add(1), "many1");
}
