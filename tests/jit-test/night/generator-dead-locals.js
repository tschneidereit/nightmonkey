// A generator that yields after leaving a scope doesn't keep the values of its variables
// alive, also when compiled code exited in between.
var consume;
function* block() {
  if (typeof block === "function") {
    let tmp = yield 1;
    consume(tmp);
  }
  yield 2;
}
function* breakFromBlock() {
  x: {
    let tmp = yield 1;
    consume(tmp);
    break x;
  }
  yield 2;
}
function run(g) {
  consume = eval("_ => {}");
  const it = g();
  assertEq(it.next().value, 1);
  let object = {};
  const ref = new WeakRef(object);
  assertEq(it.next(object).value, 2);
  object = null;
  clearKeptObjects();
  gc();
  assertEq(ref.deref(), undefined);
}
for (const g of [block, breakFromBlock]) run(g);

function* forced() {
  try {
    yield 1;
  } finally {
    consume();
  }
}
const it = forced();
it.next();
assertEq(it.return("early").value, "early");
