// stats: built again for resumes
// An inlined copy that leaves optimized code continues in the callee's baseline
// body. Here the callee is compiled in an earlier chunk of scripts than the
// caller. The caller passes a known closure, which is inlined into its copy of
// the callee. The copy can then leave at a pc where the callee's own optimized
// code never does, and the baseline body has to accept that too.
// The loop makes the baseline body call the optimized code.

globalThis.P = function (x, y) { this.x = x; this.y = y; this.log = 0; };
globalThis.change = (0, eval)(`(function (o, how) {
  if (how == 1) delete o.y;
  else if (how == 2) o.y = "y";
  else if (how == 3) o.y = 0.5;
})`);
// Functions of evaluated source are compiled in the reverse order, 256 per chunk.
(0, eval)(`
  caller = function (x, how) {
    var p = new P(x, 2);
    var r = callee(p, function (o) { o.log = o.x; if (how) change(o, how); });
    return r + ":" + p.log + ":" + p.y;
  };
  between = [${"() => 0, ".repeat(300)}];
  callee = function (p, f) { var s = p.x; for (var i = 0; i < 1; i++) f(p); return s + p.y; };
`);
// Other closures, so that the callee alone can't tell which one it calls.
for (const f of [
  o => 0, o => 1, o => 2, o => 3, o => 4, o => 5, o => 6, o => 7, o => 8, o => 9, o => 10, o => 11,
]) {
  callee(new P(0, 1), f);
}

function check(got, want) {
  if (got !== want) throw new Error(`got ${got}, want ${want}`);
}
function main() {
  for (let i = 0; i < 40; i++) {
    check(caller(i, 0), `${i + 2}:${i}:2`);
  }
  check(caller(7, 1), "NaN:7:undefined");
  check(caller(7, 2), "7y:7:y");
  check(caller(7, 3), "7.5:7:0.5");
}
