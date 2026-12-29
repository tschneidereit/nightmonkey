// Top-level `let`, `const` and `class` bindings that the snapshot holds, read and written by
// compiled code in `main`, by scripts that run later and by the GC.

let counter = 1;
const config = { step: 2 };
class Point {
  constructor(x) { this.x = x; }
  moved(d) { return new Point(this.x + d); }
}
let last = new Point(0);
globalThis.shadowed = "property";
let hidden = { value: "lexical" };
globalThis.hidden = { other: 0, value: "property" };

function advance(n) {
  for (let i = 0; i < n; i++) {
    counter += config.step;
    last = last.moved(1);
  }
}
function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}
function read() {
  try {
    return shadowed + missing;
  } catch (e) {
    return e.name;
  }
}

function main() {
  advance(1000);
  same(counter, 2001);
  same(last.x, 1000);
  for (let i = 0; i < 50; i++) {
    same(hidden.value + globalThis.hidden.value, "lexicalproperty");
    same(read(), "ReferenceError");
  }
  gc("zone", "shrinking");
  advance(10);
  same(counter, 2021);
  same(last.x, 1010);
  evaluate("counter = 5; let shadowed = 'lexical'; let missing = 7;");
  advance(1);
  same(counter, 7);
  same(read(), "lexical7");
}
