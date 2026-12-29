// Loops that read and write a private field in only some of their iterations. Compiled code
// can keep the field in a local variable and write it back at the end of the loop. That must
// not skip the check whether the object has the private name.
function make() {
  return class {
    #n = 0;
    own(flags) {
      for (let i = 0; i < flags.length; i++) if (flags[i]) this.#n = this.#n + i;
      return this.#n;
    }
    static some(o, flags) {
      for (let i = 0; i < flags.length; i++) if (flags[i]) o.#n = o.#n + i;
      return flags.length;
    }
    static nested(o, flags) {
      for (let i = 0; i < flags.length; i++) {
        if (flags[i]) for (let j = 0; j < 3; j++) if (j !== 1) o.#n -= j;
      }
    }
    static leaves(o, flags) {
      for (let i = 0; i < flags.length; i++) {
        if (flags[i]) {
          o.#n += i;
          if (i === 3) return o.#n;
        }
      }
    }
    static read(o) { return o.#n; }
  };
}
function isTypeError(f) {
  try { f(); } catch (e) { return e instanceof TypeError; }
  return false;
}

// Two evaluations of the class have different private names.
const First = make(), Second = make(), flags = [1, 0, 1, 1, 0, 1], none = [0, 0, 0];
const first = new First(), second = new Second();
const pairs = [[First, first, Second, second], [Second, second, First, first]];
for (let i = 1; i <= 30; i++) {
  for (const [C, o, Other, other] of pairs) {
    // One round adds 10, 10, -8 and 5.
    assertEq(o.own(flags), 17 * i - 7);
    assertEq(C.some(o, flags), 6);
    C.nested(o, flags);
    assertEq(C.leaves(o, flags), 17 * i);
    assertEq(C.read(o), 17 * i);
    // An object of the other evaluation: an error at the first access, and no store.
    const before = Other.read(other);
    for (const f of [C.some, C.nested, C.leaves]) {
      assertEq(isTypeError(() => f(other, flags)), true);
    }
    assertEq(C.some(other, none), 3);
    assertEq(Other.read(other), before);
  }
}
