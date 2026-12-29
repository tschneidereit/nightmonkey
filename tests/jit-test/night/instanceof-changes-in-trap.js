// `v instanceof F` runs the `getPrototypeOf` trap of a proxy `v`, which can define
// F[Symbol.hasInstance]. The site's cell assumes that F has none, and must not be armed for the
// function's new shape.
function test() {
  function F() {}
  const x = new F();
  const proxy = new Proxy({}, {
    getPrototypeOf() {
      Object.defineProperty(F, Symbol.hasInstance, { value: v => v === "yes" });
      return null;
    },
  });
  const is = v => v instanceof F;
  const all = () => [is(x), is({}), is("yes")].join();

  for (let i = 0; i < 3; i++) {
    assertEq(all(), "true,false,false");
  }
  assertEq(is(proxy), false);
  for (let i = 0; i < 3; i++) {
    assertEq(all(), "false,false,true");
  }
}
for (let i = 0; i < 5; i++) {
  test();
}
