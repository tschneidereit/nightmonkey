// `exec` and `test` of global and sticky regexps read and write `lastIndex`.
// Every call is compared with one of the same regexp with an own property, for
// which the compiled matcher isn't called directly.

function exec(re, s) { return re.exec(s); }
function test(re, s) { return re.test(s); }

function outcome(f, re, s) {
  let r = f(re, s);
  if (r && typeof r == "object") r = r.join("|") + "@" + r.index;
  return [r, re.lastIndex, RegExp.lastMatch, RegExp.$1, RegExp.leftContext].join("/");
}

let regexps = [
  /a+(b)?/, /a+(b)?/g, /a+(b)?/y, /(x*)/g, /\u{1F600}|b/gu, /a(b)/dg,
  // The matches of 16 pairs, but not of 17, are passed on by compiled code.
  /(((((((((((((((a|b)))))))))))))))/g,
  /((((((((((((((((a|b))))))))))))))))/g,
];
for (let fast of regexps) {
  let slow = new RegExp(fast.source, fast.flags);
  slow.own = 1;
  for (let s of ["", "aab", "\u{1F600}b\u{1F600}"]) {
    for (let start of [0, 1, 5, -1, "1", 2 ** 32 + 1]) {
      for (let f of [exec, test]) {
        fast.lastIndex = slow.lastIndex = start;
        for (let n = 0; n < 2; n++) {
          assertEq(outcome(f, fast, s), outcome(f, slow, s), `${fast} ${uneval(s)} ${start}`);
        }
      }
    }
  }
}

// If `lastIndex` isn't writable, the assignment throws, also after a failure.
for (let i = 0; i < 10; i++) {
  let re = /a/g;
  if (i == 9) Object.defineProperty(re, "lastIndex", { value: 0, writable: false });
  for (let s of ["ba", "b"]) {
    let threw = false;
    try { exec(re, s); } catch (e) { threw = e instanceof TypeError; }
    assertEq(threw, i == 9);
  }
}

// A replaced `exec` is seen by `test`.
RegExp.prototype.exec = () => null;
assertEq(test(/a/g, "a"), false);
