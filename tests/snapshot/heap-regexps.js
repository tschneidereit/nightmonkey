// stats: 40 regexes AOT-compiled
// The matchers of small regexps are compiled even if there are larger ones that
// would use up the limit.
const word = "(?:" + Array.from({ length: 60 }, (_, i) => "w" + i + "[a-z]{2,9}").join("|") + ")";
const small = [], large = [];
function addSmall(i) { small.push(new RegExp("^(a" + i + "|b+)\\s*(\\d{" + (i + 1) + "})$")); }
for (let i = 0; i < 20; i++) addSmall(i);
for (let i = 0; i < 6; i++) large.push(new RegExp("^" + word + "+" + i + word + "$", "i"));
for (let i = 20; i < 40; i++) addSmall(i);

function main() {
  for (let i = 0; i < 40; i++) {
    const m = small[i].exec("a" + i + " " + "7".repeat(i + 1));
    if (!m || m[1] !== "a" + i || m[2].length !== i + 1) throw new Error("small " + i);
  }
  for (let i = 0; i < 6; i++) {
    if (!large[i].test("w3abc" + i + "W5XYZ")) throw new Error("large " + i);
    if (large[i].test("w3abc" + i)) throw new Error("large, no match " + i);
  }
}
