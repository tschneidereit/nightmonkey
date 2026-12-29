// A generator's `yield` makes its result object before the operand runs, and
// compiled code leaves it out until the generator yields. If the operand throws,
// the object is made on the way to baseline's handler. An object with a known
// layout is then live across the call's throwing edge, which must not make the
// function fall back to baseline, which `--strict-coverage` reports.

function grow(o, x) {
  o["n" + x] = x;
  if (x === 3) {
    throw "grow";
  }
  return x;
}
class Source {
  constructor(p) { this.a = p; this.b = 1; }
  *caught(x) {
    try {
      yield grow(this, x);
    } catch (e) {
      yield e + this.a;
    }
    yield this.a;
  }
}
for (let i = 0; i < 40; i++) {
  let x = i % 4, s = new Source(i);
  assertEq([...s.caught(x)].join(), (x === 3 ? "grow" + i : x) + "," + i);
  assertEq(JSON.stringify(s), `{"a":${i},"b":1,"n${x}":${x}}`);
}
