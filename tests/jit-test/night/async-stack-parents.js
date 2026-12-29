// The stack of an error in an async function continues with the stack of its
// call, after "async*". The expected positions are lines of this file.

function lines(s) {
  return s.split("\n").filter(Boolean).map(l => l.replace(/@.*?:(\d+):(\d+)$/, ":$1")).join(" ");
}
function starts(expected) {
  drainJobQueue();
  assertEq(got.startsWith(expected), true, got);
}
var got;
function keep(s) { got = lines(s); }

async function leaf(wait) {
  if (wait) await null;
  return new Error("x").stack;
}
async function middle(wait) {
  return await leaf(wait);
}
function start(wait) { middle(wait).then(keep); }

async function fails() { await 1; null.p; }
function callFails() { fails().catch(e => keep(e.stack)); }

// An async generator has no parent.
async function* gen() { await 1; yield new Error("z").stack; }
function callGen() { gen().next().then(r => keep(r.value)); }

// Interpreted code that a resumed function calls.
var interpreted = new Function("return new Error('i').stack");
async function viaInterpreted() { await 1; return interpreted(); }
function callVia() { viaInterpreted().then(keep); }

function down(n, f) { return n ? down(n - 1, f) : f(true); }

for (var i = 0; i < 20; i++) {
  start(false);
  starts("leaf:16 middle:19 start:21 :");
  start(true);
  starts("leaf:16 async*middle:19 start:21 :");
  callFails();
  starts("fails:23 async*callFails:24 :");
  callGen();
  starts("gen:27");
  assertEq(got.includes("async*"), false);
  callVia();
  drainJobQueue();
  got = got.replace(/^anonymous:\S+/, "anonymous");
  starts("anonymous viaInterpreted:32 async*callVia:33 :");

  // A deep stack, and collections between the captures.
  down(30, start);
  if (i % 3 == 1) minorgc();
  if (i % 3 == 2) gc();
  starts("leaf:16 async*middle:19 start:21 " + "down:35 ".repeat(31) + ":");
}
