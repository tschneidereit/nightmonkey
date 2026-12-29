// The compiled regexp matchers must return the same matches as the engine. The
// first run of a regexp literal uses the engine's interpreter and the later ones
// the compiled matcher. A `RegExp` made at runtime is never compiled.

var latin1 = [
  "", "a", "b", "aab", "abab cc", "aabbcc", "foo123baz foobar", "key = value  ",
  "<style><script src=x>", "12x  34", "ab\ncd\r\nef\u00a0g", "\u00e9\u00c9\u00ff",
  "xxyxx", "aaaaac", "caabaa", "$1,234.50", "z".repeat(40) + "end", "ccgtagaTAcgaagt",
];
// A match at each position of a string that is searched several characters at a time.
for (var i = 0; i <= 17; i++) latin1.push("-".repeat(i) + "ag-b" + "-".repeat(17 - i));
var subjects = latin1.concat(latin1.map(s => s + "\u0100"),
                             ["\u2028a\u2029", "K\u212a", "\u0101\u0100", "\ud83d\ude00a\ud83d",
                              "\u0420\u0440\u0460", "t\u0141\u0161\u4161agta\u0161"]);

function literals() {
  return [
    /a/, /ab|cd/, /[ab]+c/i, /(a+)(b+)/, /(?:(a)|(b)|(c))+/, /(?:(a)|b)*\1/,
    /(a)(b)?\2c/, /([a-z]+)\1/i, /(.)\1/iu, /(?<=(a+))b/, /(?<!a)b/, /(?=(a+))a*b\1/,
    /(?<=\1(a))b/, /\bfoo\b|\Bbar\B/, /^\s*(\S+)\s*=\s*(.*?)\s*$/, /[^\s,;]+$/m, /\d{2,4}/g,
    /(?:a|ab)(?:c|bcd)?/y, /\W+/, /\D+\d/, /\S\s/, /.$/, /^./gm, /.+/s, /[\s\S]*?end/,
    /<script|<style|<link/i, /[ab]bbbc|[de]eeef/, /foo[a-z]+bar|foo[0-9]+baz/, /[\u0100-\u0200]/,
    /[\u00e0-\u00fd]/i, /\u212a/iu, /\ud83d\ude00/u, /[^a]/u, /[$,.\d]+/, /(z{2}){3,}?e/,
    /\u0440/i, /[^acegikmoqsuwy]+b/, /[ab]/g, /[at]g/, /agt$/,
    // The bytecode of alternatives has jumps to lower offsets that don't close a loop.
    /ag|ta/g, /ag|ta/gi, /tg|gg|cg/, /a-|b/,
    // The jumps between its loops can make the matcher larger than Wasm allows.
    /\b((?=\1(?:){0,2}?\1(?:) É)(?=\1(?:)[a-f]\D*?))|y(?:(?<!\Wb+?|_+?\s+?\1(?:)é|\d)\W*)|é(?<!(?=\1(?:)5|é+)(?:a??\1(?:)\1(?:)\1(?:)|[a-f]\S\D+)^(?=\1(?:))|\1(?:){0,2}? {0,2}?[xyz_]( a\d{2}\2(?:))|Éd{2}(\3(?:){1,3}|\2(?:){2,}\3(?:)|\S)(?:[abc]$5{1,3}|\D|\W\2(?:)+\2(?:){1,3}))/mu,
  ];
}

function match(re, s, lastIndex) {
  re.lastIndex = lastIndex;
  var m = re.exec(s);
  return JSON.stringify([m, m && m.index, re.lastIndex]);
}

for (var re of literals()) {
  // A different source keeps it from sharing the compiled matcher.
  var reference = new RegExp("(?:)" + re.source, re.flags);
  match(re, "", 0);
  for (var s of subjects) {
    for (var start of [0, 1, s.length]) {
      assertEq(match(re, s, start), match(reference, s, start), re + " on " + JSON.stringify(s));
    }
  }
}
