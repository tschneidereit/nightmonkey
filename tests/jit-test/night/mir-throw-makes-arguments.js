// A call that throws leaves for baseline's handler, and the arguments object
// that the function has not made yet is made on the way. An object with a known
// layout is then live across the call's throwing edge, which must not make the
// function fall back to baseline, which `--strict-coverage` reports.

function pass(o) { return o; }
function reshape(o) {
  delete o.a;
  o.z = 9;
  throw "t";
}
function Caught(p, f) {
  try {
    this.a = p;
    f(this);
    this.b = 1;
  } catch (e) {
    this.e = e + arguments[0] + arguments.length;
  }
}
for (let i = 0; i < 20; i++) {
  assertEq(JSON.stringify(new Caught(i, pass)), `{"a":${i},"b":1}`);
  assertEq(JSON.stringify(new Caught(i, reshape)), `{"z":9,"e":"t${i}2"}`);
}
