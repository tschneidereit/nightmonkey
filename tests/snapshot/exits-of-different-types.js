// Exits of one function whose frames only differ in the type of a local. The code that writes
// the frame may be shared by exits, but not by those that box a value in different ways.

const values = {
  "i * 2 | 0": i => i * 2,
  "i > 3": i => i > 3,
  "i * 0.5 - 1": i => i * 0.5 - 1,
  "'s' + i": i => "s" + i,
  "w": (i, w) => w,
};
const functions = [];
for (const odd in values) {
  for (const even in values) {
    // Each branch exits before it reads `t`, if `w[i]` isn't a number.
    const f = new Function("w", `
      const out = [];
      let t;
      for (let i = 0; i < 7; i++) {
        if (i & 1) { t = ${odd}; const z = w[i] - 1; out.push(t, z); }
        else { t = ${even}; const z = w[i] - 1; out.push(t, z); }
      }
      return out;`);
    functions.push([f, values[odd], values[even], `${odd}, ${even}`]);
  }
}
// The analysis doesn't see that this isn't a number.
const hidden = JSON.parse("[5]");

function main() {
  for (let k = 0; k < 7; k++) {
    for (const [f, odd, even, name] of functions) {
      const w = [1, 2, 3, 4, 5, 6, 7];
      w[k] = hidden;
      const out = f(w);
      for (let i = 0; i < 7; i++) {
        const want = (i & 1 ? odd : even)(i, w);
        if (!Object.is(out[2 * i], want) || out[2 * i + 1] !== w[i] - 1) {
          throw new Error(`${name}: ${out} at ${i}`);
        }
      }
    }
  }
}
