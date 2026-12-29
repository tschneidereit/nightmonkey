// Arithmetic on BigInts isn't predicted to give numbers. Check fields of new
// objects and of objects in the snapshot, which hold BigInts only, or BigInts
// and numbers.
class Amount {
  constructor(v) { this.v = v * 10n ** BigInt(2); this.unit = 1n; }
  add(o) { this.v = this.v + o.unit * 2n; return this; }
  get isZero() { return !this.v; }
}
class Either {
  constructor(v) { this.v = v; }
  step() { this.v = this.v * this.v - this.v; return this.v; }
}
const kept = [];
for (let i = 0; i < 40; i++) kept.push(new Amount(BigInt(i)));
const mixed = [new Either(3n), new Either(3), new Either(1.5)];

function check(actual, expected) {
  if (actual !== expected) throw new Error(`got ${String(actual)}, expected ${String(expected)}`);
}
function errorOf(f) {
  try { f(); } catch (e) { return e.name; }
}
function count(x) { let n = x; n++; n--; --n; return n; }

function main() {
  let sum = 0n, zeros = 0;
  for (let round = 0; round < 50; round++) {
    for (const a of kept) {
      if (a.isZero) zeros++;
      sum += a.add(kept[0]).v;
    }
    check(new Amount(BigInt(round)).add(kept[0]).v, BigInt(round) * 100n + 2n);
    check(new Either(3n).step(), 6n);
    check(new Either(3).step(), 6);
    check(count(5n), 4n);
    check(count(5), 4);
  }
  check(sum, 4002000n);
  check(zeros, 1);
  check(mixed.map((e) => e.step()).join(), "6,6,0.75");

  // Values of another type in fields that held BigInts.
  kept[5].v = 2.5;
  check(errorOf(() => kept[5].add(kept[0])), "TypeError");
  kept[5].unit = 3;
  check(kept[5].unit * 2, 6);

  // A function that is only named like the builtin.
  {
    const BigInt = (x) => x + 0.5;
    for (let i = 0; i < 60; i++) check(BigInt(i) * 2, 2 * i + 1);
  }
}
