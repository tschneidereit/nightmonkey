// Property stores outside of loops go through one function. The functions with the stores are
// called through a table, so that they aren't inlined and know nothing of the object.

function check(ok, what) { if (!ok) throw new Error(what); }

class Point { constructor(x, y) { this.x = x; this.y = y; } }
class Checked { constructor() { this.log = 0; } set x(v) { this.log = v; } }
class Fixed { get x() { return 7; } }
function sum(p) { return p.x + p.y; }

const table = {
  setX(o, v) { o.x = v; return o; },
  setXStrict(o, v) { "use strict"; o.x = v; },
  setTag(o, v) { o.tag = v; return o; },
  setNext(o, v) { o.next = v; },
};
const shapes = Array.from({ length: 12 }, (_, i) => ({ ["p" + i]: 0, x: 0 }));
const frozen = Object.freeze({ x: 1 });
const old = { next: null };

function step(i) {
  // Overwrites in one shape, and in more shapes than the site remembers.
  check(sum(table.setX(new Point(i, 1), i + 1)) === i + 2, "class " + i);
  check(table.setX(shapes[i % shapes.length], i).x === i, "shape " + i);
  // The class predicts an int32.
  check(sum(table.setX(new Point(1, 2), "t" + i)) === `t${i}2`, "string " + i);
  check(sum(table.setX(new Point(1, 2), i + 0.5)) === i + 2.5, "double " + i);
  // Adds to objects with and without a layout.
  check(table.setTag(new Point(i, i), "a").tag === "a", "add to a point " + i);
  check(table.setTag({ i }, i).tag === i, "add " + i);
  // Stores that run code, do nothing or fail.
  check(table.setX(new Checked(), i).log === i, "setter " + i);
  check(table.setX(new Fixed(), i).x === 7 && table.setX(frozen, i).x === 1, "no store " + i);
  check(table.setX(5, i) === 5, "primitive " + i);
  for (const o of [frozen, null]) {
    let error;
    try { table.setXStrict(o, i); } catch (e) { error = e; }
    check(error instanceof TypeError, "strict store " + i);
  }
  // An old object gets the only reference to a new one.
  table.setNext(old, { tag: "new" + i });
  minorgc();
  check(old.next.tag === "new" + i, "next " + i);
}

function main() {
  for (let i = 0; i < 100; i++) step(i);
  // A setter appears on the prototype after the add was recorded.
  let seen = 0;
  Object.defineProperty(Object.prototype, "tag", { set(v) { seen = v; } });
  check(table.setTag({ i: 1 }, 42).tag === undefined && seen === 42, "setter on a prototype");
}
