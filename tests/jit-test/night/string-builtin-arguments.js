// `slice`, `substring` and `substr` have direct paths for int32 arguments. Check them
// with arguments of all types against plain implementations.

const toInteger = x => Math.trunc(+x) || 0;
const clamp = (x, lo, hi) => (x < lo ? lo : x > hi ? hi : x);
function chars(s, from, to) {
  let out = "";
  for (let i = from; i < to; i++) out += s[i];
  return out;
}
function slice(s, a, b) {
  const n = s.length, at = x => clamp(x < 0 ? n + x : x, 0, n);
  return chars(s, at(toInteger(a)), b === undefined ? n : at(toInteger(b)));
}
function substring(s, a, b) {
  const n = s.length, x = clamp(toInteger(a), 0, n), y = b === undefined ? n : clamp(toInteger(b), 0, n);
  return chars(s, Math.min(x, y), Math.max(x, y));
}
function substr(s, a, b) {
  const n = s.length, i = toInteger(a), from = clamp(i < 0 ? n + i : i, 0, n);
  return chars(s, from, b === undefined ? n : clamp(from + toInteger(b), from, n));
}

const args = [0, 1, 3, 6, 100, -1, -3, -100, 1.5, -0, NaN, Infinity, -Infinity, 2 ** 31, undefined, null, "2"];
const rope = "left half, " + args.length + " right half";
for (const s of ["", "abcdef", "caf\u00e9 \u20ac\ud83d", rope]) {
  for (const a of args) {
    for (const b of args) {
      assertEq(s.slice(a, b), slice(s, a, b));
      assertEq(s.substring(a, b), substring(s, a, b));
      assertEq(s.substr(a, b), substr(s, a, b));
    }
  }
}

// Conversions run in order, and their exceptions reach the caller.
function error(f) {
  try { f(); } catch (e) { return e.constructor; }
}
for (let i = 0; i < 20; i++) {
  const order = [];
  const object = v => ({ valueOf() { order.push(v); return v; } });
  assertEq("abcdef".substring(object(4), object(1)), "bcd");
  assertEq("abcdef".slice(object(2), object(-1)), "cde");
  assertEq(order.join(), "4,1,2,-1");
  assertEq(error(() => "abc".slice(1n)), TypeError);
  assertEq(error(() => "abc".substr({ valueOf() { throw new RangeError(); } })), RangeError);
  assertEq(error(() => String.prototype.slice.call(null, 1)), TypeError);
  assertEq(String.prototype.substring.call(12345, 1, 3), "23");
}
