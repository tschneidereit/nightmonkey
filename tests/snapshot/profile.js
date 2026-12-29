// A profile leaves out the functions and blocks that never ran.
// profile
// stats: night: profile: 4 scripts ran, 
class Point {
  constructor(x, y) { this.x = x; this.y = y; }
  plus(p) { return new Point(this.x + p.x, this.y + p.y); }
  toString() { return "never"; }
}
function never(n) { return n < 2 ? n : never(n - 1) + never(n - 2); }
function sum(points) {
  let s = new Point(0, 0);
  for (const p of points) {
    if (p.x === "never") return never(p.y);
    s = s.plus(p);
  }
  return s;
}
function main() {
  const s = sum([new Point(1, 2), new Point(3.5, 4)]);
  if (s.x !== 4.5 || s.y !== 6) throw new Error(`${s.x} ${s.y}`);
}
