// The environments of blocks and loop iterations are allocated inline: new ones for blocks,
// copies in a `for` loop, and uninitialized ones in a `for-of` loop. One with too many
// variables for this is made by the runtime.

function copied(n) {
  const fs = [];
  for (let i = 0, j = n; i < n; i++, j--) {
    fs.push(() => i++ * 10 + j);
  }
  return fs;
}
function blocks(xs) {
  const fs = [];
  for (const x of xs) {
    let y = x * 2;
    fs.push(d => (y += d) * 10 + x);
  }
  return fs;
}
function uninitialized(n) {
  const errors = [];
  for (let i = 0; i < n; i++) {
    const early = () => late;
    try {
      early();
    } catch (e) {
      errors.push(e.name);
    }
    let late = i;
    errors.push(early());
  }
  return errors.join();
}
function wide(n) {
  const fs = [];
  for (let i = 0; i < n; i++) {
    let [a, b, c, d, e, f, g, h, j, k, l, m, o, p, q, r, s, t] = "abcdefghjklmopqrst";
    fs.push(() => a + b + c + d + e + f + g + h + j + k + l + m + o + p + q + r + s + t + i++);
  }
  return fs;
}

for (let round = 0; round < 12; round++) {
  let fs = copied(4);
  assertEq(fs.map(f => f()).join(), "4,13,22,31");
  assertEq(fs[0](), 14);
  fs = blocks([1, 2, 3]);
  if (round % 4 === 1) {
    minorgc();
  } else if (round % 4 === 3) {
    gc();
  }
  assertEq(fs.map(f => f(1)).join(), "31,52,73");
  assertEq(uninitialized(2), "ReferenceError,0,ReferenceError,1");
  fs = wide(2);
  assertEq(fs[1]() + fs[1]() + fs[0](), "abcdefghjklmopqrst1abcdefghjklmopqrst2abcdefghjklmopqrst0");
}
