// Two calls of the constructor pass a number that the analysis can see, and the others
// something that it can't type. Without a claim for the number, objects of all calls keep
// the claims for their other fields.

function same(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}
class Token {
  constructor(line, value) { this.line = line; this.value = value; }
  get text() { return this.value; }
  is(v) { return this.value === v; }
  next() { return this.line + 1; }
}
const parse = () => JSON.parse('["x", 1.5, null, [2], "12"]');
let unknown = parse();
const early = new Token(1, unknown[0]);
function tokens(i) {
  return [
    new Token(i, unknown[0]),
    new Token(i, unknown[1]),
    new Token(i, unknown[2]),
    new Token(i, unknown[3]),
    new Token(i, Number.parseInt(unknown[4], 10)),
    new Token(i, Number.parseInt("7", 8)),
  ];
}
function main() {
  for (let i = 0; i < 40; i++) {
    unknown = parse();
    const all = tokens(i), want = [...unknown.slice(0, 4), 12, 7];
    all.forEach((t, k) => {
      same(t.text, want[k]);
      same(t.is(want[k]) && !t.is("y"), true);
      same(t.next(), i + 1);
    });
    all[5].value = "changed";
    same(all[5].text, "changed");
    same(early.text, i ? i - 1 : "x");
    early.value = i;
    same(early.next(), 2);
  }
  print("ok");
}
