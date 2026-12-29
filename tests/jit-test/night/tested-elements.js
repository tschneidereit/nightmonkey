// Reads past the end of an array whose value the program tests give `undefined`
// without leaving the compiled code, unless something on the prototype chain has
// elements.

function drain(a) { let i = 0, s = 0, x; while ((x = a[i++]) !== undefined) s += x; return s; }
function numbers(a) {
  let n = 0;
  for (let i = 0; i < 8; i++) if (typeof a[i] === "number") n++;
  return n;
}
function text(a) { let s = ""; for (let i = 0; i < 8; i++) s += a[i] ?? "-"; return s; }

function run() {
  let ints = [1, 2, 3, 0];
  assertEq(drain(ints), 6);
  assertEq(numbers(ints), 4);
  assertEq(text(ints), "1230----");
  assertEq(text([3, 1, , 4]), "31-4----");
}
for (let i = 0; i < 30; i++) run();

// Other kinds of receivers at the same site, in a call that the analysis doesn't see.
let hidden = (0, eval)("text");
let ints = (0, eval)("[1, 2, 3, 0]");
let bytes = new Uint8Array([3, 0]);
let getters = Object.defineProperty([3], 5, { get() { return 7; } });
for (let i = 0; i < 20; i++) {
  assertEq(hidden(bytes), "30------");
  assertEq(hidden(getters), "3----7--");
  assertEq(hidden("ab"), "ab------");
  assertEq(hidden(new Proxy([1], { get: (t, k) => k == 3 ? "p" : t[k] })), "1--p----");
}

// Elements that turn up on the prototypes, as values and as accessors.
Object.prototype[6] = "o";
assertEq(hidden(ints), "1230--o-");
assertEq(hidden(bytes), "30------");
delete Object.prototype[6];
Object.defineProperty(Array.prototype, 7, { get() { return this.length; }, configurable: true });
assertEq(hidden(ints), "1230---4");
delete Array.prototype[7];
Object.setPrototypeOf(ints, new Proxy([], { get: (t, k) => k == 4 ? "trap" : undefined }));
assertEq(hidden(ints), "1230trap---");
