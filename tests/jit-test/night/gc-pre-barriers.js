// While the GC marks incrementally, a store must mark the value that it replaces, also if the new
// value is a number. Each kind of store here overwrites the only references to objects after the
// program has moved them to an array that the GC doesn't visit anymore.

const N = 500;
const value = i => ({ id: i });
class Holder {
  constructor(v) { this.next = v; }
}
const holder = i => new Holder(value(i));
function* generator(v) {
  const kept = yield;
  kept.push(v);
  v = 0;
  yield;
}
function started(i) {
  const g = generator(value(i));
  g.next();
  return g;
}
function closure(i) {
  let v = value(i);
  return kept => { kept.push(v); v = 0; };
}
var global;
function setGlobal(i) {
  if (i === 0) {
    global = value(0);
  }
}

// A store in a loop is compiled inline, and others call a shared function.
function takeFields(holders, kept) {
  for (const h of holders) {
    kept.push(h.next);
    h.next = 0;
  }
}
const each = take => (holders, kept) => holders.forEach(h => take(h, kept));
const kinds = {
  field: [holder, takeFields],
  sharedField: [holder, each((h, kept) => { kept.push(h.next); h.next = 0; })],
  element: [i => [value(i), 1], each((h, kept) => { kept.push(h[0]); h[0] = 0; })],
  closure: [closure, each((h, kept) => h(kept))],
  generator: [started, each((h, kept) => h.next(kept))],
  global: [setGlobal, (holders, kept) => { kept.push(global); global = 0; }],
};
for (const kind in kinds) {
  const [make, take] = kinds[kind];
  const makeAll = () => Array.from({ length: N }, (_, i) => make(i));
  // The first stores may go to the runtime.
  take(makeAll(), []);
  const holders = makeAll();
  gc();
  startgc(1);
  const kept = [];
  take(holders, kept);
  finishgc();
  // Reuse the memory of what was freed.
  const junk = Array.from({ length: 2 * N }, () => ({ id: "junk" }));
  kept.forEach((v, i) => assertEq(v.id, i, kind));
}
