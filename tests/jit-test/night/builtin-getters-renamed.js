// Optimized code expects a size or a regexp's flag by the name of the property, but a program can
// define the engine's getters under any name. Read getters of both kinds under both kinds of names.

const getter = (proto, name) => Object.getOwnPropertyDescriptor(proto, name).get;
const typedArray = Object.getPrototypeOf(Uint8Array.prototype);
const getters = [
  [new Map([[1, 2], [3, 4]]), getter(Map.prototype, "size"), 2],
  [new Float64Array(5), getter(typedArray, "byteLength"), 40],
  [new DataView(new ArrayBuffer(8), 4), getter(DataView.prototype, "byteOffset"), 4],
  [/x/g, getter(RegExp.prototype, "global"), true],
  [/x/g, getter(RegExp.prototype, "sticky"), false],
];
const reads = {
  size: o => o.size,
  length: o => o.length,
  byteLength: o => o.byteLength,
  global: o => o.global,
};

for (const name in reads) {
  for (const [object, get, want] of getters) {
    // A getter that was changed isn't read directly anymore, so this uses a new prototype.
    const proto = Object.create(Object.getPrototypeOf(object), { [name]: { get } });
    Object.setPrototypeOf(object, proto);
    gc();
    for (let i = 0; i < 10; i++) {
      assertEq(reads[name](object), want);
    }
  }
}
