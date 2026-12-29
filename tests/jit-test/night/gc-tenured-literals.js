// Compiled code allocates a literal in the tenured heap if nearly all of its objects are promoted
// (`free_list_alloc` in lower.rs). Check that the objects are intact after GCs, and that the
// literal still works when its objects are short-lived again.

const live = new Array(500);

function tree(depth, tag) {
  if (depth === 0) {
    return { array: [0, 1, 2, 3, tag], string: "a string for the key " + tag, nested: [[tag]] };
  }
  return { left: tree(depth - 1, tag), right: tree(depth - 1, tag) };
}
function check(t, tag) {
  while (t.left) {
    check(t.right, tag);
    t = t.left;
  }
  assertEq(t.array.join(), "0,1,2,3," + tag);
  assertEq(t.string, "a string for the key " + tag);
  assertEq(t.nested[0][0], tag);
  assertEq(Object.keys(t).join(), "array,string,nested");
}

// The literals are used again after each major GC.
function build(n) {
  let list = null;
  for (let i = 0; i < n; i++) {
    list = { value: i, next: list };
  }
  return list;
}
for (let round = 0; round < 12; round++) {
  let list = build(2000);
  gc();
  for (let i = 1999; list; list = list.next, i--) {
    assertEq(list.value, i);
  }
}

gcparam("maxNurseryBytes", 1024 * 1024);
for (const retain of [true, false, true]) {
  for (let i = 0; i < 5000; i++) {
    const t = tree(4, "key-0123456789-" + i);
    if (retain) {
      live[i % live.length] = t;
    }
    if (i % 97 === 0) {
      check(t, "key-0123456789-" + i);
    }
  }
  live.forEach((t, i) => check(t, "key-0123456789-" + (4500 + i)));
}
