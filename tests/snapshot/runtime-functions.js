// stats: (12 rootless scripts,
// Functions made by `eval` and the Function constructor before the snapshot are compiled, whatever
// refers to them.

const map = new Map([["f", new Function("return 'map'")]]);
const inner = (0, eval)("(function (a) { return function (b) { return a * b; }; })")(6);

// Direct eval: the functions see the variables of the caller, those that the evaluated code
// declares there, and later changes of both.
function direct(source, v) {
  var local = v;
  return { f: eval(source), set(x) { local = x; } };
}
const made = direct("var made = 7; (function () { return made++ + local; })", 1);
const removed = (function () {
  const f = eval("var gone = 1; (function () { return typeof gone; })");
  return { f, remove: () => eval("delete gone") };
})();
const hasWith = new Function("o", "with (o) { return (function () { return p; })(); }");

const Klass = (0, eval)("(class { #p = 3; add(q) { return this.#p + q; } })");
const suspended = new Function("return (function* () { yield 1; yield 2; })")()();
suspended.next();
const throws = new Function("x", "\n\n  throw new Error(x);\n//# sourceURL=made-by-hand.js");

function check(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}

function main() {
  for (let i = 0; i < 10; i++) {
    check(map.get("f")(), "map");
    check(inner(7), 42);
    made.set(i);
    check(made.f(), 7 + 2 * i);
    check(hasWith({ p: i }), i);
    check(new Klass().add(i), 3 + i);
  }
  check(removed.f(), "number");
  removed.remove();
  check(removed.f(), "undefined");
  check(suspended.next().value, 2);
  try {
    throws(1);
  } catch (e) {
    check(e.stack.split("\n")[0], "anonymous@made-by-hand.js:5:9");
  }
}
