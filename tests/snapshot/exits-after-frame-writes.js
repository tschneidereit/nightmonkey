// options: --mir-inner-onramp-bytes 0
// An exit writes only those locals to the frame whose slots don't have their values yet. In the
// inner loop, a slot also gets another value, so an exit in a later iteration has to write it.

const seen = [], objects = [0, 1, 2, 3].map(q => ({ q }));
function note(o) { seen[0] = o; }

// `t` and `a` are `b` at the start of each iteration, but another object at the second call of
// `note`. `w[i] - r` exits if `w[i]` isn't a number.
function f(w, a) {
  const out = [], b = a;
  for (let r = 0; r < 2; r++) {
    let t = b;
    note(t);
    note(a);
    for (let i = 0; i < 4; i++) {
      const z = w[i] - r;
      out.push(t.q, a.q, z);
      t = a = objects[i];
      note(i);
      out.push(t.q, a.q);
      t = a = b;
    }
  }
  return out;
}

// The analysis doesn't see that these aren't numbers.
const hidden = JSON.parse("[[5], {}]");

function main() {
  for (const value of hidden) {
    for (let k = 3; k >= 0; k--) {
      const w = [1, 2, 3, 4];
      w[k] = value;
      const want = [0, 1].flatMap(r => w.flatMap((x, i) => ["b", "b", x - r, i, i])).join();
      const got = f(w, { q: "b" }).join();
      if (got !== want) throw new Error(`${k}: ${got} instead of ${want}`);
    }
  }
}
