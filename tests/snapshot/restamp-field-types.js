// A setter that adds a field moves an object from its constructor's class to one
// with more fields. The object must not claim the type of the added field if the
// value has another one. Otherwise a read takes a number for the address of an
// object, or the address of a string for a number.

function check(got, want) {
  if (!Object.is(got, want)) throw new Error(`${String(got)} instead of ${want}`);
}

// The analysis doesn't know the classes of the objects in it, so it doesn't see what the
// stores to them do.
const bag = [{ e: 1 }, [2], "s", 3, { f: 1 }];
function hidden(o) { bag[bag.length] = o; return bag[bag.length - 1]; }

class Parent {
  constructor(p) { this.y = 1; this.c = p; }
  get child() { return this._child; }
  set child(v) { this._child = v; }
  get childZ() { return this._child.z; }
}
function writeChild(o, v) { o.child = v; return o.c; }
function readChildZ(o) { return o.childZ; }

// This setter calls a function after its store, which may change the field again.
let hook = () => {};
class Hooked {
  constructor(p) { this.x = 0.5; this.b = p; }
  get h() { return this._h; }
  set h(v) { this._h = v; hook(this); }
}
function writeHooked(o, v) { o.h = v; return o.b; }
function sumHooked(o) { return o.x + o.h; }

function main() {
  for (let i = 0; i < 40; i++) {
    const p = new Parent(i), h = new Hooked(i);
    writeChild(p, { z: i });
    check(readChildZ(p), i);
    writeHooked(h, i);
    check(sumHooked(h), i + 0.5);
  }
  for (let i = 0; i < 20; i++) {
    const p = new Parent(1), h = new Hooked(1);
    // As an address, this is outside of the memory.
    writeChild(hidden(p), 0x7fffff00);
    check(readChildZ(p), undefined);
    hook = o => { Object.assign(hidden(o), { _h: "12" }); };
    writeHooked(h, 1);
    hook = () => {};
    check(sumHooked(h), "0.512");
    // The object still takes values of the predicted type.
    writeHooked(h, 3);
    check(sumHooked(h), 3.5);
  }
  print("ok");
}
