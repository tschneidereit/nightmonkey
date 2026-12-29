// A collection between the allocation of a literal and the definition of its fields moves the
// literal out of the nursery. The new values of its fields must survive the next collection.
// The functions are called through `repeat`, so that the allocations aren't in a loop.
const kept = [];

function repeat(n, f) {
  if (n > 0) {
    repeat(n - 1, f);
    f(n - 1);
  }
}
function collected(i) {
  minorgc();
  return { i };
}

const make = i => { kept[i] = { first: collected(i), second: { i }, third: [i] }; };
const garbage = i => ({ i: -1, a: [i], b: { i } });
const check = i => {
  const { first, second, third } = kept[i];
  if (first.i !== i || second.i !== i || third[0] !== i) throw new Error(`literal ${i}`);
};

function main() {
  for (let round = 0; round < 5; round++) {
    repeat(50, make);
    minorgc();
    for (let i = 0; i < 20; i++) repeat(200, garbage);
    repeat(50, check);
  }
}
