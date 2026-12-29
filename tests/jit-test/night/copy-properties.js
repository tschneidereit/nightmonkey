// Copies for `{...x}` and `{a, ...rest}` are remembered by the shapes of their
// objects. Check repeated copies, and the objects that need the generic copy.

function show(o) {
  return Reflect.ownKeys(o).map(k => String(k) + "=" + o[k]).join();
}
function spread(x) { return { ...x }; }
function between(x, y) { return { a: "first", ...x, y }; }
function overAccessor(x) { return { get a() { return "getter"; }, ...x }; }
function rest({ a, ...r }) { return r; }
function restOfKey(k, { [k]: _, ...r }) { return r; }
function sum(o) {
  const c = { ...o };
  return c.a + c.b;
}
function wide(n) {
  const o = {};
  for (let k = 0; k < n; k++) o["p" + k] = k;
  return o;
}
class P { #p = 1; constructor(i) { this.a = i; } }

for (let i = 0; i < 40; i++) {
  if (i % 10 == 5) gc();
  assertEq(show(spread({ a: i, b: { i } })), `a=${i},b=[object Object]`);
  assertEq(show(between({ b: i }, 7)), `a=first,b=${i},y=7`);
  assertEq(show(between({ b: i, a: 1 }, 7)), `a=1,b=${i},y=7`);
  assertEq(show(rest({ a: 1, b: i })), `b=${i}`);
  // The names to leave out.
  assertEq(show(restOfKey("b", { a: 1, b: i, c: "c" })), "a=1,c=c");
  assertEq(show(restOfKey("c", { a: 1, b: i, c: "c" })), `a=1,b=${i}`);
  assertEq(show(spread(new P(i))), `a=${i}`);

  // Accessors and attributes of the source or the target.
  assertEq(show(overAccessor({ a: i })), `a=${i}`);
  let gets = 0;
  assertEq(show(spread({ get a() { return gets++; } })), "a=0");
  assertEq(gets, 1);
  const hidden = Object.defineProperty({ a: 1, b: i }, "a", { enumerable: false });
  assertEq(show(spread(hidden)), `b=${i}`);
  const thawed = spread(Object.freeze({ a: i }));
  thawed.a = 5;
  assertEq(thawed.a, 5);

  // Elements aren't in the shape.
  const e = { a: i };
  assertEq(show(spread(e)), `a=${i}`);
  e[0] = "zero";
  assertEq(show(spread(e)), `0=zero,a=${i}`);

  // More properties than fixed slots, and more than a remembered copy has.
  for (const n of [20, 33]) assertEq(show(spread(wide(n))), show(wide(n)));

  assertEq(sum({ a: i, b: 1 }), i + 1);
}
// The values can have other types than those of earlier copies.
assertEq(sum({ a: "s", b: 1 }), "s1");
