// `Function.prototype.toString` with the snapshot's source text compressed, which
// is the default.
function decl(a, b) { return a + b; }
class Klass { #p = 1; get p() { return this.#p; } }
// More than one chunk of 64 KB, with a function across the boundary, and with
// two-byte characters. The inner functions haven't been compiled yet.
const filler = "// \u0416 filler line to get past a chunk\n".repeat(2500);
const across = `function across() {\n${filler}return "across"; }`;
const [acrossFn, inner] = (0, eval)(`(function () {
  ${across}
  function inner(n) { return () => n + 1; }
  return [across, inner];
})`)();
const constructed = new Function("a", "return a + 1;");

function check(got, want) {
  if (got !== want) throw new Error(`${got} instead of ${want}`.slice(0, 200));
}

function main() {
  for (let round = 0; round < 2; round++) {
    check(String(decl), "function decl(a, b) { return a + b; }");
    check(String(Klass), "class Klass { #p = 1; get p() { return this.#p; } }");
    check(String(acrossFn), across);
    check(String(constructed), "function anonymous(a\n) {\nreturn a + 1;\n}");
    gc();
  }
  // Functions that the resumed program makes have their source in every mode.
  check(String(new Function("return 7")), "function anonymous(\n) {\nreturn 7\n}");
  check(decl(1, 2), 3);
  check(new Klass().p, 1);
  check(acrossFn(), "across");
  check(inner(4)(), 5);
  check(constructed(1), 2);
}
