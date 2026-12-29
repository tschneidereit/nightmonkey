// The objects that the top level makes get the layouts of their classes at build time, also if they
// have more properties than the layout, or if only a `Map` refers to them. Check objects whose
// properties the layout doesn't describe.
// stats: 16 snapshot objects stamped

class Item {
  constructor(id, title) { this.id = id; this.title = title; this.stock = 1; }
  read() { return `${this.id}:${this.title}:${this.stock}`; }
  take() { this.stock--; return this.stock; }
}
const items = new Map();
for (let i = 0; i < 10; i++) {
  items.set(i, new Item(i, "item"));
}

const wide = new Item(20, "wide");
for (let i = 0; i < 40; i++) {
  wide["p" + i] = i;
}
const accessor = new Item(21, "accessor");
Object.defineProperty(accessor, "size", { get() { return this.stock * 2; } });

const deleted = new Item(22, "deleted");
delete deleted.id;
deleted.id = 6;
const frozen = Object.freeze(new Item(23, "frozen"));
const getter = Object.defineProperty(new Item(24, "getter"), "stock", { get: () => 8 });
const retyped = new Item({ toString: () => "object" }, 5);
const moved = Object.setPrototypeOf(new Item(25, "moved"), { read: () => "moved" });

function same(got, want) {
  if (got !== want) {
    throw new Error(`got ${String(got)}, want ${String(want)}`);
  }
}

function main() {
  for (let round = 0; round < 10; round++) {
    const stock = 1 - round;
    items.forEach((item, i) => same(item.read(), `${i}:item:${stock}`));
    same(wide.read() + wide.p39, `20:wide:${stock}39`);
    same(accessor.size, 2 * stock);
    same(deleted.read(), `6:deleted:${stock}`);
    same(retyped.read(), `object:5:${stock}`);
    for (const o of [...items.values(), wide, accessor, deleted, retyped]) {
      same(o.take(), stock - 1);
    }
    same(frozen.read(), "23:frozen:1");
    same(getter.read(), "24:getter:8");
    same(moved.read(), "moved");
  }
}
