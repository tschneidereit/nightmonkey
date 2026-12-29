// A GC can run while another realm is current, whose globals have the same names. What is cached of
// this realm's globals, and the zone for inline strings, must be this realm's.

var state = "mine", number = 1;
function read() { return state + number; }
function isArray(a) { return a instanceof Array; }
function concat(n) {
  let s = "a string of some length ";
  for (let i = 0; i < n; i++) {
    s = s + i;
  }
  return s;
}
function check() {
  assertEq(read(), "mine1");
  assertEq(isArray([]), true);
}

for (const options of [{ newCompartment: true }, { sameCompartmentAs: this }]) {
  for (let i = 0; i < 200; i++) {
    check();
  }
  const g = newGlobal(options);
  g.eval(`
    var state = "other", number = 50;
    function major() { gc(); }
    function minor() {
      const a = [];
      for (let i = 0; i < 300000; i++) {
        a[i & 63] = { i };
      }
    }
    function store(o) { o.number = 7; o.state = "stored"; }
  `);
  g.major();
  check();
  g.minor();
  check();
  const strings = Array.from({ length: 2000 }, (_, i) => concat(i % 40));
  g.gc();
  check();
  strings.forEach((s, i) => assertEq(s, concat(i % 40)));
  g.store(this);
  assertEq(read(), "stored7");
  state = "mine";
  number = 1;
}
