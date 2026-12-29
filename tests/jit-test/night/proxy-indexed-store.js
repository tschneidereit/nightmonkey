// A proxy has its data at the offsets at which native objects have pointers to slots and elements.
// Check that an indexed store to a proxy and a `push` don't read an elements pointer there.

function store(o, k, v) { o[k] = v; }
function push(o, v) { return Array.prototype.push.call(o, v); }

let defines = 0;
const target = [, 1];
const proxy = new Proxy(target, {
  defineProperty(t, k, d) { defines++; return Reflect.defineProperty(t, k, d); },
});
for (let i = 0; i < 20; i++) {
  store(proxy, i, i * 2);
}
assertEq(defines, 20);
assertEq(target[19], 38);
for (let i = 20; i < 40; i++) {
  assertEq(push(proxy, i), i + 1);
}
// Each `push` also sets the length.
assertEq(defines, 60);
