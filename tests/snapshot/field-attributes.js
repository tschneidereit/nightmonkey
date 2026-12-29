// A field that the analysis predicts at a slot can be an accessor or read-only. Compiled code must
// not read or write the slot of such a field.

function check(actual, expected) {
  if (actual !== expected) throw new Error(`got ${String(actual)}, expected ${String(expected)}`);
}

// The analysis can't see what these functions do.
const any = (0, eval)("x => x");
let sets = 0;
const define = (0, eval)(`(function (o, how) {
  if (how === 1) Object.defineProperty(o, "a", { get() { return "get"; }, set(v) { sets++; } });
  if (how === 2) Object.defineProperty(o, "a", { value: "fixed" });
})`);
function Made(how) { define(this, how); this.a = any(1); this.b = any(2); }
// An init method of an object that is already constructed.
function Init() {}
Init.prototype.init = function (how) {
  define(this, how);
  this.a = any(1);
  this.b = any(2);
  return this;
};
function Point(a) { this.a = a; this.b = 2; }
for (const F of [Made, Init, Point]) {
  F.prototype.write = function (v) { this.a = v; return this.a; };
}
function write(o, v) { o.a = v; return o.a; }

const make = how => [new Made(how), new Init().init(how)];
const early = [0, 1, 2].map(make);
const frozen = Object.freeze(new Point(5));
const literal = Object.freeze({ a: 5, b: 6 });

function main() {
  for (let i = 0; i < 10; i++) {
    for (let how = 0; how < 3; how++) {
      for (const o of [...early[how], ...make(how)]) {
        const before = sets;
        check(write(o, 7), [7, "get", "fixed"][how]);
        check(o.write(8), [8, "get", "fixed"][how]);
        check(sets - before, how === 1 ? 2 : 0);
        check(o.b, 2);
      }
    }
    check(new Point(i).write(3) + write({ a: i, b: 1 }, 4), 7);
    check(write(frozen, i), 5);
    check(frozen.write(i), 5);
    check(write(literal, i), 5);
    check(frozen.b + literal.b, 8);
  }
}
