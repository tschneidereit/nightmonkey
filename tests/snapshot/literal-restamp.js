// A literal has the layout that a class has before `f` is added. It escapes to a read of `f`,
// since `f` is an accessor elsewhere. Then `f` is added to another object, which moves that
// object to the longer layout. The claim on the literal must not outlive this, or the method
// isn't compiled in MIR.

function Other() {}
Object.defineProperty(Other.prototype, "f", {
  get() { return this._f; }, set(v) { this._f = v; }, configurable: true,
});
class Item {
  constructor(p) { this.a = p; }
  fill() {
    const list = [];
    this.f = ({ a: true }).f;
    list[list.length] = ({ f: -2.25 }).a;
    return this["f"];
  }
}

function main() {
  for (const want of [undefined, 5]) {
    if (want) Object.prototype.f = want;
    for (let i = 0; i < 20; i++) {
      const item = new Item(i);
      const got = item.fill();
      if (got !== want || Object.keys(item).join() !== "a,f") throw new Error(`${i}: ${got}`);
    }
  }
}
