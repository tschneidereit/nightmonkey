// Calls of builtins that the engine implements in JavaScript go directly to their
// scripts. Check their results, also after the program has replaced one, and results of
// string methods that aren't the int32 that the build expects.

function check(got, want) {
  if (!Object.is(got, want)) throw new Error(`got ${String(got)}, want ${String(want)}`);
}

const kinds = (v) => [Number.isInteger(v), Number.isSafeInteger(v), Number.isFinite(v), Number.isNaN(v)].join();
const cut = (s, from, to) => s.slice(from, to);
const code = (s, i) => s.charCodeAt(i);
const find = (s, c) => s.indexOf(c) + s.lastIndexOf(c) + s.search(c);

function main() {
  for (let i = 0; i < 40; i++) {
    check(kinds(i), "true,true,true,false");
    check(kinds(i + 0.5), "false,false,true,false");
    check(kinds(NaN), "false,false,false,true");
    check(kinds(2 ** 60), "true,false,true,false");
    check(kinds("1"), "false,false,false,false");
    check(cut("abcdef", 1, -1), "bcde");
    check("x".padStart(6, "-"), "-----x");
    check(code("abc", 1), 98);
    check(code("abc", 3), NaN);
    check(find("banana", "n"), 8);
    check(find("banana", "x"), -3);
  }
  Number.isNaN = () => true;
  String.prototype.slice = () => "cut";
  check(kinds(1), "true,true,true,true");
  check(cut("abcdef", 1, -1), "cut");
}
