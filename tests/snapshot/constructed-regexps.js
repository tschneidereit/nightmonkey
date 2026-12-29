// Regexps created by the constructor while the snapshot is built are compiled, for
// both string encodings, and so are those that the script creates from constants.
// stats: night: 6 regexes AOT-compiled (12 matcher variants) of 6

function check(actual, expected) {
  if (String(actual) !== expected) throw new Error(`got ${actual}, expected ${expected}`);
}

// A failed constructor call leaves a regexp without a pattern in the heap.
try { new RegExp("("); } catch (e) {}

// Doesn't show these patterns to the compiler as constants.
var re = (pattern, flags) => new RegExp(pattern, flags);

var digits = "[0-9]+";
var number = re("(" + digits + ")-(" + digits + ")");
var anyCase = re("stra(ss|\u00df)e", "i");
class Sub extends RegExp {}
var sub = new Sub("s(u)b?");
// Has already matched, and is found only through an object.
var used = { re: re("u[sz]ed") };
used.re.test("unused");
// Matches a plain string.
var atom = re("plain");

function main() {
  for (var i = 0; i < 3; i++) {
    for (var pad of ["", "\u4e00 "]) {
      check(number.exec(pad + "tel 555-1234"), "555-1234,555,1234");
      check(anyCase.exec(pad + "Hauptstra\u00dfe"), "stra\u00dfe,\u00df");
      check(sub.exec(pad + "a sub"), "sub,u");
      check(used.re.test(pad + "uzed"), "true");
      check(atom.test(pad + "explain"), "true");
    }
    // Has a pattern that the snapshot has a matcher for.
    check(re("(" + digits + ")-(" + digits + ")").exec("1-2"), "1-2,1,2");
    // The same pattern with other flags doesn't share the matcher. No code that
    // ran before the snapshot calls the constructor with these arguments.
    check(new RegExp("U[SZ]ED", "i").test("used"), "true");
    check(used.re.test("USED"), "false");
  }
}
