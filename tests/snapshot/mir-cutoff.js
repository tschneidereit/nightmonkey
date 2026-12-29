// options: --small-mir-bytes 0 --mir-cutoff 100000
// stats: 1 scripts without MIR body, 3 without inlining
// The cutoff leaves out the MIR body of a large function that isn't called from a
// loop. The same function called from a loop keeps it, also with its inlined calls,
// which add little to its size. So does the same function made by the Function
// constructor. A function that is mostly inlined calls loses them.
const pick = (o, k) => (k in o ? o[k] : -1);
const lines = n => Array.from({ length: n }, (_, i) =>
  `r += pick(o, "k${i}") * ${i + 1}; if (r > 1e9) r = r % 9973; o.k${i % 7} = r & 255;`).join("\n");
const body = n => `let r = 0;\n${lines(n)}\nreturn r;`;
const make = (name, n) => (0, eval)(`(function ${name}(o) { ${body(n)} })`);
globalThis.pick = pick;
const add = (o, a) =>
  (o.k1 + a) * (o.k3 - a) + (o.k1 ^ a) % 7 - (o.k3 | a) + (a > 3 ? o.k1 * 3 : o.k3 * 5) + (o.k1 & a);
const adds = o => {
  let r = add(o, 1) + add(o, 2) - add(o, 3);
  for (let i = 0; i < 3; i++) r = add(o, i) + add(o, r & 7) - add(o, i + 1) + add(o, i + 2);
  return r;
};
const once = make("once", 60);
const inLoop = make("inLoop", 60);
// Its call isn't resolved.
const generated = new WeakMap([[lines, new Function("o", body(60))]]);
function start() { return once({ k1: 2, k3: 4 }); }

function main() {
  const first = start();
  for (let i = 0; i < 200; i++) {
    const r = inLoop({ k1: 2, k3: 4 });
    if (r !== first) throw new Error(`${r} instead of ${first}`);
    const a = adds({ k1: 2, k3: 4 });
    if (a !== 35) throw new Error(`adds: ${a}`);
  }
  if (generated.get(lines)({ k1: 2, k3: 4 }) !== first) throw new Error("generated");
}
