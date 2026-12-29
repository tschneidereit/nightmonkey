// Stores to elements of `arguments` write the object directly, unless the store
// needs more than that.

function sloppy(a, b) {
  arguments[0] = a + 1;
  arguments[1] = { b };
  return [a, b === arguments[1], arguments[0]].join();
}
function strict(a) {
  "use strict";
  arguments[0] = a + 1;
  return a + "," + arguments[0];
}
// The formal is in the call object.
function captured(a) {
  const get = () => a;
  arguments[0] = "new";
  const first = get();
  a = "newer";
  return first + "," + arguments[0];
}
function outside() {
  arguments[2] = "x";
  arguments[-1] = "y";
  return [arguments.length, arguments[2], arguments[-1], Object.keys(arguments)].join();
}
for (let i = 0; i < 100; i++) {
  assertEq(sloppy(i, 2), [i + 1, true, i + 1].join());
  assertEq(strict(i), i + "," + (i + 1));
  assertEq(captured(i), "new,newer");
  assertEq(outside(1, 2), "2,x,y,0,1,2,-1");
}

// Objects with a deleted or redefined element, and objects that are frozen.
function store(args) { args[0] = "stored"; return args[0] + "," + Object.keys(args); }
function makeSloppy(a) { return arguments; }
function makeStrict(a) { "use strict"; return arguments; }
let seen;
for (let i = 0; i < 50; i++) {
  for (const make of [makeSloppy, makeStrict]) {
    let args = make(1, 2);
    delete args[0];
    assertEq(store(args), "stored,0,1");
    args = make(1, 2);
    Object.defineProperty(args, 0, { set(v) { seen = v + i; }, get: () => "got" });
    assertEq(store(args), "got,0,1");
    assertEq(seen, "stored" + i);
    assertEq(store(Object.freeze(make(1, 2))), "1,0,1");
  }
}
