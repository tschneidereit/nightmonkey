// profile
// options: --small-mir-bytes 0 --mir-cutoff 30000
// stats: 1 scripts without MIR body
// Of two large functions, the one that ran often by the profile keeps
// its MIR body. The analysis doesn't know who calls them.
const lines = n => Array.from({ length: n }, (_, i) =>
  `r += o.k${i % 7} * ${i + 1}; if (r > 1e9) r = r % 9973; o.k${i % 5} = r & 255;`).join("\n");
const make = (name, n) => (0, eval)(`(function ${name}(o) { let r = 0;\n${lines(n)}\nreturn r; })`);
const table = { often: make("often", 60), once: make("once", 61) };
const object = () => ({ k0: 1, k1: 2, k2: 3, k3: 4, k4: 5, k5: 6, k6: 7 });

function main() {
  const last = table[["once"][0]](object()), first = table[["often"][0]](object());
  if (!(last > 0)) throw new Error(`once: ${last}`);
  for (let i = 0; i < 2000; i++) {
    const r = table[["often"][0]](object());
    if (r !== first) throw new Error(`${r} instead of ${first}`);
  }
}
