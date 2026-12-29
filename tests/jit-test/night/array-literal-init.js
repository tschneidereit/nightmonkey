// The elements of an array literal are stored without checking the array
// (`init_elem_inline` in lower.rs). Check literals with holes and spreads, and with
// elements that collect garbage, throw or suspend.

function collect() {
  minorgc();
  return { a: 1 };
}
function thrower() { throw "thrown"; }
function* generator() { return [1, yield 2, "a", yield 3]; }

function test(o) {
  const holes = [1, , 3];
  assertEq(1 in holes, false);
  const spread = [...holes, 4, ...[, o]];
  assertEq(1 in spread, true);
  assertEq(spread[5], o);

  // After the collection, the array is tenured and needs a barrier.
  const mixed = [{ o }, collect(), { o }, 1.5];
  minorgc();
  assertEq(mixed[0].o, o);
  assertEq(mixed[1].a, 1);
  assertEq(mixed[2].o, o);

  let thrown;
  try { thrown = [1, o, thrower(), 4]; } catch (e) { thrown = e; }
  assertEq(thrown, "thrown");

  const it = generator();
  it.next();
  it.next(o);
  const suspended = it.next(5).value;
  assertEq(suspended[1], o);
  assertEq(suspended[3], 5);
}

for (let i = 0; i < 40; i++) test({ i });
