// The locals and operands that a generator saves survive nursery and incremental
// collections, for a generator in the nursery and for a tenured one.

function* keeper(n) {
  let before = { n }, text = "t" + n, big = BigInt(n), number = n + 0.5, last;
  for (let i = 0; ; i++) {
    let fresh = { i }, short = "s" + i;
    let received = [{ i }, yield i];
    assertEq(fresh.i + received[0].i, 2 * i);
    assertEq(short, "s" + i);
    assertEq(received[1].token, "r" + i);
    assertEq(before.n, n);
    assertEq(text, "t" + n);
    assertEq(big, BigInt(n));
    assertEq(number, n + 0.5);
    if (last) assertEq(last.token, "r" + last.id);
    if (i % 4 == 0) last = received[1];
  }
}

function run() {
  let generators = [1, 2].map(keeper);
  for (let i = 0; i < 40; i++) {
    if (i == 10) gc();
    if (i % 5 == 4) minorgc();
    if (i == 20) startgc(1);
    if (i > 20 && gcstate() != "NotActive") gcslice(1);
    for (let g of generators) {
      assertEq(g.next({ id: i - 1, token: "r" + (i - 1) }).value, i);
    }
  }
  finishgc();
}

for (let i = 0; i < 10; i++) run();
