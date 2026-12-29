// `f.call(t, ...)` and calls of bound functions enter a compiled `f` without
// the engine's generic call.

function viaCall(f, t, a, b) { return f.call(t, a, b); }
function viaCall0(f) { return f.call(); }
function invoke(f, a, b) { return f(a, b); }
function catches(f) { try { f(); } catch (e) { return e.constructor.name; } return "none"; }

function show(a, b, c) { "use strict"; return [this, a, b, c, arguments.length].join(); }
function last() { return arguments.length + ":" + arguments[arguments.length - 1]; }
class C {}

for (var i = 0; i < 40; i++) {
  assertEq(viaCall(show, "t", i, 2), `t,${i},2,,2`);
  assertEq(viaCall0(show), ",,,,0");
  assertEq(invoke(show.bind("t"), i, 2), `t,${i},2,,2`);
  assertEq(invoke(show.bind("t", 1), i, 2), `t,1,${i},2,3`);
  assertEq(invoke(last.bind(null, 1, 2, 3, 4, 5, 6, 7), i, 9), "9:9");
  // Targets that take the generic path, at the same sites.
  assertEq(viaCall(Math.max, null, i, 7), Math.max(i, 7));
  assertEq(viaCall({ call: () => "own" }, 1), "own");
  assertEq(viaCall(show.bind("b", 0), "ignored", i, 2), `b,0,${i},2,3`);
  assertEq(invoke(Math.max.bind(null, 3), i, 1), Math.max(3, i));
  assertEq(invoke(show.bind("t", 1).bind("x", 2), i, 4), `t,1,2,${i},4`);
  assertEq(catches(() => viaCall(C, {})), "TypeError");
  assertEq(catches(() => invoke(C.bind(null))), "TypeError");
  assertEq(catches(() => viaCall(() => { throw new RangeError(); })), "RangeError");
}

// Garbage collections while the only references are in the callee's frame.
function collects(o, p) { gc(); return this.t + o.n + p.n; }
for (var i = 0; i < 10; i++) {
  assertEq(viaCall(collects, { t: 1 }, { n: i }, { n: 2 }), 3 + i);
  assertEq(invoke(collects.bind({ t: 1 }, { n: i }), { n: 2 }), 3 + i);
}

// The stack has both functions, and unlimited recursion throws.
function where() { return new Error().stack.split("\n", 2).map(l => l.split("@")[0]).join(); }
function forever(a) { return forever.call(this, a) + 1; }
var again;
function rebound(a) { return again(a) + 1; }
again = rebound.bind(null);
for (var i = 0; i < 3; i++) {
  assertEq(viaCall(where), "where,viaCall");
  assertEq(invoke(where.bind(null)), "where,invoke");
  assertEq(catches(() => forever(1)), "InternalError");
  assertEq(catches(() => rebound(1)), "InternalError");
}

// A replaced `Function.prototype.call`.
Function.prototype.call = function () { return "replaced"; };
assertEq(viaCall(show, 1, 2, 3), "replaced");
