// options: --source plain
// `Function.prototype.toString` with the source text as it is.
function decl(a, b) { return a + b; }
const twoByte = "function twoByte() { return '\u0416'; }";
const [twoByteFn, inner] = (0, eval)(`(function () {
  ${twoByte}
  function inner(n) { return () => n + 1; }
  return [twoByte, inner];
})`)();

function check(got, want) {
  if (got !== want) throw new Error(`${got} instead of ${want}`);
}
function main() {
  check(String(decl), "function decl(a, b) { return a + b; }");
  check(String(twoByteFn), twoByte);
  check(inner(4)(), 5);
}
