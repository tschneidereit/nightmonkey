// Literals and closures outside of loops are allocated by shared functions. The functions with
// the allocations are called through a table, so that they aren't inlined into a loop.

function check(ok, what) { if (!ok) throw new Error(what); }

const make = {
  empty: () => ({}),
  object: a => ({ p0: a, p1: "two", p2: 5.5, p3: [a], p4: { a }, p5: () => a }),
  hole: a => [a, , a],
  large: a => [a, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19],
};
function step(i) {
  check(Object.keys(make.empty()).length === 0, "empty");
  const value = { i }, o = make.object(value);
  check(Object.keys(o).join() === "p0,p1,p2,p3,p4,p5" && o.p2 === 5.5, "object");
  check(o.p3[0] === value && o.p4.a === value && o.p5() === value, "inner objects");
  const hole = make.hole(i);
  check(hole.length === 3 && !(1 in hole) && hole[2] === i, "hole");
  check(make.large(i).join() === i + ",1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19", "large");
}

// Calls `f(i)` for each `i` below `n` without a loop.
function repeat(n, f) {
  if (n > 0) {
    repeat(n - 1, f);
    f(n - 1);
  }
}

// The values are only reachable from this function. It runs so often that collections happen at
// each of its allocations.
function live(a) {
  const text = "text " + a, list = [a], object = { a };
  const all = { list, inner: [text, { object }], f: () => object.a + list[0] };
  check(all.f() === 2 * a && all.inner[0] === "text " + a, "live " + a);
  check(all.list === list && all.inner[1].object === object, "live objects " + a);
}

// Each site has its own count for pretenuring. The objects of `keep` survive collections. Those
// of `keepInLoop` do too, and are allocated inline. The baseline tier doesn't pretenure.
const old = {}, kept = [], inline = [];
const keep = i => { kept.push({ value: old }); };
const keepInLoop = () => {
  for (let i = 0; i < 200; i++) inline.push({ value: old });
};
const tenured = objects => objects.some(o => !isNurseryAllocated(o));
function pretenuring() {
  for (let round = 0; round < 4; round++) {
    for (let i = 0; i < 100; i++) {
      repeat(200, keep);
      keepInLoop();
    }
    minorgc();
  }
  kept.length = inline.length = 0;
  repeat(200, keep);
  keepInLoop();
  check(!tenured(inline) || tenured(kept), "objects that survive aren't pretenured");
}

function main() {
  for (let i = 0; i < 40; i++) step(i);
  for (let i = 0; i < 500; i++) repeat(200, live);
  pretenuring();
}
