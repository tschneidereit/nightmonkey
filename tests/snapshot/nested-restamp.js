// A constructor calls a method on `this` that has another function add the last fields. That
// function moves the object to a longer layout while the constructor still holds it. The
// constructor has to compile in MIR.

function fill(o, v) { o.b = v; o.c = 0.75; }
function Item(a, both, v) { this.a = a; this.init(both, v); }
Item.prototype.init = function (both, v) {
  if (both) { fill(this, v); return; }
  this.c = 3.5;
};
function read(o) { return `${o.a} ${o.b} ${o.c}`; }
read(new Item(7, true, 1234.5));

function main() {
  for (let i = 0; i < 40; i++) {
    const both = i % 3 > 0;
    const got = read(new Item(i, both, i + 0.5));
    const want = both ? `${i} ${i + 0.5} 0.75` : `${i} undefined 3.5`;
    if (got !== want) throw new Error(`${got}, not ${want}`);
  }
  print("ok");
}
