// Objects in the snapshot with values of another type than the class predicts. The key is
// computed, so the build doesn't see these stores. The analysis has no model of some of the
// values, such as a `Map`, a rope or a bigint.
// stats: 32 with TYPES
class Count {
  constructor(n) { this.n = n; this.next = n + 1; }
  add() { return this.n + this.next; }
  type() { return typeof this.n; }
}
const counts = [];
for (let i = 0; i < 40; i++) counts.push(new Count(i));
const hidden = ["n", "next"].map(name => name.split("").join(""));
let rope = "0123456789abcdef";
rope += counts.length + "0123456789abcdef";
const values = [new Map(), new Set(), rope, 5n << 70n, new Date(NaN), null, "s", {}];
values.forEach((value, i) => { counts[i][hidden[i & 1]] = value; });

function add(count) {
  try {
    return String(count.add());
  } catch (e) {
    return e.name;
  }
}

function main() {
  const want = [
    "[object Map]1 object",
    "1[object Set] number",
    rope + "3 string",
    "TypeError number",
    "Invalid Date5 object",
    "5 number",
    "s7 string",
    "7[object Object] number",
    "17 number",
  ];
  for (let round = 0; round < 20; round++) {
    want.forEach((text, i) => {
      const got = `${add(counts[i])} ${counts[i].type()}`;
      if (got !== text) throw new Error(`${i}: got ${got}, want ${text}`);
    });
  }
}
