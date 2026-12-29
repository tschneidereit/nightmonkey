// The self-hosted array builtins are inlined with the closure that they call, if
// the callee is the builtin that its name predicts.

function each(a, f) { return a.forEach(f); }
function map(a, f, t) { return a.map(f, t); }
function find(a, f) { return a.find(f); }
function reduce(a, f) { return a.reduce(f); }
function thrown(f) {
  try { f(); } catch (e) { return e; }
}

// The stack of an exception doesn't show the builtin's own frame.
function thrower() { throw new Error("x"); }
function throwing() { [1].map(function callback() { thrower(); }); }
function names(e) { return e.stack.split("\n").slice(0, 3).map(l => l.split("@")[0]).join(); }

class Sub extends Array {}

for (let i = 0; i < 5; i++) {
  assertEq(each([1], x => x), undefined);
  let all = function (x, i, a) { return this.v + x + i + a.length; };
  assertEq(uneval(map([1, , 3], all, { v: "v" })), '["v103", , "v323"]');
  assertEq(find([1, 2, 3], x => x > 1), 2);
  assertEq(reduce([1, 2, 3], (a, b) => a + "-" + b), "1-2-3");
  assertEq(names(thrown(throwing)), "thrower,callback,throwing");

  // What isn't a function throws, also for an empty array.
  assertEq(thrown(() => each([])) instanceof TypeError, true);
  assertEq(thrown(() => map([1], 5)) instanceof TypeError, true);

  // Another function with a builtin's name, and a builtin on another receiver.
  assertEq(each({ forEach: f => f("own") }, x => x), "own");
  let fake = { map: Array.prototype.map, length: 2, 0: 1, 1: 2 };
  assertEq(map(fake, x => x * 2).join(), "2,4");
  assertEq(map(Sub.of(1, 2), x => x) instanceof Sub, true);
}

Array.prototype.forEach = () => "replaced";
assertEq(each([1], x => x), "replaced");
