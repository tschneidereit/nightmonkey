// options: --source none
// `Function.prototype.toString` without source text, and functions that would
// be compiled from it on their first call.
function decl(a, b) { return a + b; }
class Klass { #p = 1; get p() { return this.#p; } }
const inner = (0, eval)("(function () { return function inner(n) { return () => n + 1; }; })")();
const constructed = new Function("a", "return a + 1;");

function check(got, want) {
  if (got !== want) throw new Error(`${got} instead of ${want}`);
}
function native(name) { return `function ${name}() {\n    [native code]\n}`; }

function main() {
  check(String(decl), native("decl"));
  check(String(Klass), native("Klass"));
  check(String(inner), native("inner"));
  check(String(constructed), native("anonymous"));
  // Functions that the resumed program makes have their source in every mode.
  check(String(new Function("return 7")), "function anonymous(\n) {\nreturn 7\n}");
  check(decl(1, 2), 3);
  check(new Klass().p, 1);
  check(inner(4)(), 5);
  check(constructed(1), 2);
}
