// String.prototype.replace, match and split run natively if no other script code
// can run. Check the native versions, and the cases that need the engine's.

function results() {
  assertEq("foxo".replace(/o/g, "--"), "f--x--");
  assertEq("a\u0416".replace(/a/, "\u0416"), "\u0416\u0416");
  assertEq("a\u0416".replace(/\u0416/, "b"), "ab");
  assertEq("foo".replace(/o/g, 1), "f11");
  assertEq("abc".replace(/(b)(x)?/, "[$1$2$3$$$&$`$'$01]"), "a[b$3$bacb]c");
  assertEq("\u{1f600}".replace(/(?:)/gu, "-"), "-\u{1f600}-");
  assertEq("xa1b2".match(/[a-z]\d/g).join(), "a1,b2");
  assertEq("xa1".match(/([a-z])\d/).index, 1);
  assertEq("foo".match(/x/g), null);
  assertEq("".split(/,/).length, 1);
  assertEq("a1b2c".split(/([a-z])\d/).join(), ",a,,b,c");
  // The statics describe the last match.
  assertEq(RegExp.$1 + RegExp.lastMatch + RegExp.leftContext + RegExp.rightContext, "bb2a1c");
  // A long string gives a rope.
  assertEq(("fox" + "-".repeat(1024)).replace(/x/, "o").slice(0, 5), "foo--");
}

function functions() {
  // The function sees the current match, and can use and change the regexp.
  let re = /(o)|(a)/g, log = [];
  let text = "foxa".replace(re, (m, o, a, at) => {
    log.push(m, o, a, RegExp.leftContext, re.lastIndex);
    re.lastIndex = 1;
    /./.exec("zz");
    gc();
    return at;
  });
  assertEq(text, "f1x3");
  assertEq(log.join(), "o,o,,f,0,a,,a,fox,1");
  assertEq("aba".replace(re, () => "ob".replace(re, "-")), "-bb-b");
  assertEq("aaa".replace(re, () => { re.compile("b", ""); return "c"; }), "ccc");

  let once = /o/;
  once.lastIndex = 1;
  assertEq("foo".replace(once, () => "x"), "fxo");
  assertEq(once.lastIndex, 1);
  let error;
  try { "foo".replace(/o/g, () => { throw 1; }); } catch (e) { error = e; }
  assertEq(error, 1);
}

function others() {
  assertEq("foo".replace(/(?<vowel>o)/, "[$<vowel>]"), "f[o]o");
  assertEq("a,b,c".split(/,/, 2).join(), "a,b");
  let sticky = /o/y;
  sticky.lastIndex = 1;
  assertEq("foo".replace(sticky, "x"), "fxo");
  assertEq(sticky.lastIndex, 2);
  let own = /o/g;
  own.exec = () => null;
  assertEq("foo".replace(own, "x"), "foo");
}

for (let i = 0; i < 3; i++) {
  results();
  functions();
  others();
}

RegExp.prototype.constructor = { [Symbol.species]: function () { return /b/y; } };
assertEq("aobo".split(/o/).join(), "ao,o");
