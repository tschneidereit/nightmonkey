// Calls outside of loops go through one function. The callees come from tables, so that most
// sites have no likely callee.

function check(ok, what) { if (!ok) throw new Error(what); }
function caught(f) { try { f(); } catch (e) { return e; } }

function call(f, a) { return f(a); }
function callThis(o, a, b) { return o.f(a, b); }
function callTwice(f) {
  const a = f();
  const b = f();
  return [a, b];
}
function keep(f, a) {
  const kept = { a };
  return [f(a), kept.a];
}

const inc = a => a + 1;
function args(a, b) { return [this.id, a, b, arguments.length].join(); }
const bound = args.bind({ id: "b" }, 7);
const callees = [inc, Math.abs, String, new Proxy(inc, {}), class {}, undefined, x => { throw x; }];

// The line of the caller of `new Error`.
const callerLine = e => Number(e.stack.split("\n")[1].match(/:(\d+):\d+$/)[1]);

// The callee stores a string in a field for which the class predicts an int32. The computed key
// hides the store from the analysis.
class Count { constructor(n) { this.n = n; } }
const [key] = Object.keys(new Count(0));
const visits = [c => {}, c => Reflect.set(c, key, "s")];
function across(f, c) {
  const before = c.n + 1;
  f(c);
  return before + (c.n + 1);
}

function step(i) {
  const results = callees.slice(0, 4).map(f => call(f, -i)).join();
  check(results === [1 - i, i, -i, 1 - i].join(), "results " + results);
  check(callThis({ f: args, id: "o" }, i, "x") === `o,${i},x,2`, "this " + i);
  check(callThis({ f: bound }, i, "x") === `b,7,${i},3`, "bound " + i);
  // Exceptions of the call itself and of the callee.
  check(caught(() => call(callees[4 + i % 2], i)) instanceof TypeError, "uncallable " + i);
  check(caught(() => call(callees[6], i)) === i, "thrown value " + i);
  // A stack has the line of each call.
  const [first, second] = callTwice(() => new Error()).map(callerLine);
  check(second === first + 1, `lines ${first} and ${second}`);
  // Values that are live over a call that collects garbage.
  const o = { i }, [made, kept] = keep(x => { gc(); return { x }; }, o);
  check(made.x === o && kept === o, "kept " + i);
  check(across(visits[0], new Count(i)) === 2 * i + 2, "same type " + i);
  if (i % 20 === 19) check(across(visits[1], new Count(i)) === `${i + 1}s1`, "other type " + i);
}

function main() {
  for (let i = 1; i < 60; i++) step(i);
}
