// A generator that yields in the `finally` of a `return()` finishes in a later
// `next()`. It is closed then, however the call of `next` resumed it.

function* twice(n) { try { yield n; } finally { yield 1; yield 2; } }
function* throws(n) { try { yield n; } finally { yield 1; throw "own"; } }
function* outer(n) { try { yield* twice(n); } finally { yield 3; } }

function text(r) { return r.value + (r.done ? "." : ""); }
function next(g) { try { return text(g.next()); } catch (e) { return "!" + e; } }
function run(g) {
  let l = [text(g.next()), text(g.return("R"))];
  for (let i = 0; i < 4; i++) l.push(next(g));
  return l.join(" ");
}

for (let i = 0; i < 40; i++) {
  assertEq(run(twice(i)), `${i} 1 2 R. undefined. undefined.`);
  assertEq(run(throws(i)), `${i} 1 !own undefined. undefined. undefined.`);
  assertEq(run(outer(i)), `${i} 1 2 3 undefined. undefined.`);
}
