// mir: func @s\d+ \(formals=3(?:(?!func @|root onramp).)*root onramp(?:(?!func @|root onramp).)*(?:func @|\z)
// Every exit of a function whose `arguments` object is left out creates that object. So that
// such a function doesn't get too large, only its outermost loop has an entry, not the inner one.
function f(x, n, o) {
  let s = 0;
  for (let i = 0; i < n; i++) {
    for (let j = 0; j < n; j++) {
      s += o.v + j;
    }
  }
  return s + ":" + arguments.length + ":" + arguments[0];
}
function main() {
  for (const v of [1, 0.5, "s"]) {
    const got = f("x", 3, { v });
    const want = { 1: "18:3:x", 0.5: "13.5:3:x", s: "0s0s1s2s0s1s2s0s1s2:3:x" }[v];
    if (got !== want) throw new Error(`${got} instead of ${want}`);
  }
}
