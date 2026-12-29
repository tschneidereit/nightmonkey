// A loop reads and writes elements of `this` in a constructor. The check that the
// object has addressable elements moves ahead of the loop, where `this` comes in as
// an object under construction.
function sink(x) { return x; }
class Named {
  constructor(v) {
    this.a = v;
    let s = 0;
    for (let i = 0; i < 5; i++) {
      if (this[1] !== undefined) {
        s++;
      }
      sink(this);
      this[2] = i;
    }
    this.s = s;
  }
}
class Copies {
  constructor(v, k) {
    this.a = v;
    this.b = 1;
    for (let i = 0; i < 3; i++) {
      this[k] = this[k];
    }
  }
}
for (let i = 0; i < 20; i++) {
  assertEq(JSON.stringify(new Named(i)), `{"2":4,"a":${i},"s":0}`);
  assertEq(JSON.stringify(new Copies(i, "b")), `{"a":${i},"b":1}`);
  assertEq(1 in new Copies(i, 1), true);
}
