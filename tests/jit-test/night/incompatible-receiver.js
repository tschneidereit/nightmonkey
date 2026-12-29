// A self-hosted method that rejects its receiver throws a TypeError that names the method, also if
// its frame is compiled or the nearest interpreted frame is that of evaluated code.

function* generator() { yield 1; }
const next = iterable => iterable[Symbol.iterator]().next;
const other = newGlobal({ newCompartment: true });
const wrapped = other.eval("[1]");
const f = () => {};
const replace = rx => RegExp.prototype[Symbol.replace].call(rx, "a", "b");

const incompatible = "method called on incompatible";
const incompatibleRegExp =
  "RegExp.prototype.[Symbol.replace] called on incompatible receiver: Object";
const cases = [
  [() => Map.prototype.forEach.call(new Set(), f), `forEach ${incompatible} Set`],
  [() => eval("Map.prototype.forEach.call(new Set(), f)"), `forEach ${incompatible} Set`],
  [() => next(generator()).call(null), `next ${incompatible} null`],
  // `RegExpExec` of an object that isn't a regexp.
  [() => replace({}), incompatibleRegExp],
  [() => replace({ exec: RegExp.prototype.exec }), incompatibleRegExp],
  [() => replace({ exec: () => 1 }), "RegExp exec method should return object or null"],
  // The error is of the realm of the wrapped object.
  [() => Map.prototype.forEach.call(wrapped, f), `forEach ${incompatible} Array`, other.TypeError],
];
for (const [call, want, ErrorOfRealm = TypeError] of cases) {
  for (let i = 0; i < 5; i++) {
    let error;
    try {
      call();
    } catch (e) {
      error = e;
    }
    assertEq(error instanceof ErrorOfRealm, true);
    assertEq(error.message, want);
  }
}

// These receivers are accepted.
assertEq(next([]).call(other.eval("[5].values()")).value, 5);
assertEq(replace({ exec: () => ({ index: 0, length: 1, 0: "a" }) }), "b");
