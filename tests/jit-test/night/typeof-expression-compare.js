// `typeof e == "name"` is compiled to a test of the type, also if `e` isn't a variable, for which
// the bytecode has a `Typeof` and a comparison of strings.

function kind(a, i) {
  if (typeof a[i] == "number") return "number";
  if ("string" === typeof a[i]) return "string";
  if (typeof a[i] == "function") return "function";
  if (typeof a[i] == "nothing") return "wrong";
  return typeof a[i] != "undefined" ? "other" : "undefined";
}
const values = [1.5, "s", kind, undefined, createIsHTMLDDA(), null, new Proxy(kind, {})];
const kinds = ["number", "string", "function", "undefined", "undefined", "other", "function"];

// The types are known at compile time.
function known(o) {
  const n = o.v * 2, s = o.v + "";
  return [
    typeof (n + 1) === "number", typeof (n + 1) === "string", typeof (s + "x") !== "string",
    typeof { n } === "function",
  ].join();
}

// `typeof name` gives "undefined" if there is no such variable, but `typeof` of an expression that
// ends with a name must throw.
const unbound = () => typeof noSuchVariable === "undefined";
function throwing() {
  try {
    return typeof (0, noSuchVariable);
  } catch (e) {
    return e.name;
  }
}

for (let round = 0; round < 20; round++) {
  kinds.forEach((want, i) => assertEq(kind(values, i), want));
  assertEq(known({ v: round }), "true,false,false,false");
  assertEq(unbound(), true);
  assertEq(throwing(), "ReferenceError");
}
