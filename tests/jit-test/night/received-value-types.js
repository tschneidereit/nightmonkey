// The values that `await` and `yield` receive can have any type, also in a field that is
// initialized with a value of another type.

class Context {
  constructor() { this.user = null; }
}
const values = [{ id: 1 }, { id: 2.5, name: "x" }, { name: "y" }, null, 7, "text", undefined, [1]];
const describe = v => v === null || typeof v !== "object" ? String(v) : "id" + v.id;
const expected = values.map(describe).join();

async function load(v) { return v; }
async function fromAwait() {
  const context = new Context(), seen = [];
  for (const v of values) {
    context.user = await load(v);
    seen.push(describe(context.user));
  }
  assertEq(seen.join(), expected);
}

function* receiver(context, seen) {
  while (true) {
    context.user = yield;
    seen.push(describe(context.user));
  }
}
function fromYield() {
  const seen = [], g = receiver(new Context(), seen);
  g.next();
  values.forEach(v => g.next(v));
  assertEq(seen.join(), expected);
}

let done = 0;
for (let i = 0; i < 20; i++) {
  fromYield();
  fromAwait().then(() => { done++; });
}
drainJobQueue();
assertEq(done, 20);
