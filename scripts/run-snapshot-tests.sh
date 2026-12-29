#!/usr/bin/env bash
# Run the tests for the snapshot flow (tests/snapshot/*.js): compile each with
# `nightmonkey` and run the resulting module in Wasmtime, which calls the
# test's `main()`. A test passes if all its scripts are compiled
# (`--strict-coverage`) and the module exits with 0. If it has a line
# `// stats: <text>`, `nightmonkey --stats` must also print `<text>`. Options in
# a line `// options: <options>` are passed to `nightmonkey`. Each line
# `// mir: <regex>` holds a Perl regex, in which `.` also matches a newline, that
# has to match the output of `--dump-mir`. With a line
# `// profile`, the test is first compiled and run to make a profile, and the
# module compiled with that profile is tested. Compiling and running a test may
# each take two minutes.
#
#   scripts/run-snapshot-tests.sh [build-dir]
set -uo pipefail

here=$(cd "$(dirname "$0")/.." && pwd)
build=${1:-$here/build}
PATH=$PATH:$HOME/bin
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
pass=0
limit() {
  perl -e 'alarm 120; exec @ARGV or exit 126' "$@"
}
# profile <test>: writes the profile of a run of the test to $tmp/test.prof
profile() {
  rm -f "$tmp/test.prof"
  limit "$build/bin/nightmonkey" --strict-coverage --profile-generate --shell "$build/bin/js" "$1" -o "$tmp/out.wasm" 2>&1 &&
    limit wasmtime run --dir "$tmp" --env NIGHT_PROFILE="$tmp/test.prof" "$tmp/out.wasm" 2>&1
}
# has_mir <regexes>: whether the text on stdin matches each line of <regexes>
has_mir() {
  perl -0777 -ne 'BEGIN { @res = split /\n/, shift } for my $re (@res) { /$re/s or print("no match: $re\n"), exit 1 }' "$1"
}
for t in "$here"/tests/snapshot/*.js; do
  mir=$(sed -n 's|^// mir: ||p' "$t")
  stats=$(sed -n 's|^// stats: ||p' "$t")
  read -ra options < <(sed -n 's|^// options: ||p' "$t")
  [ -z "$mir" ] || options+=(--dump-mir)
  if grep -q '^// profile$' "$t"; then
    profile "$t"
    options+=(--profile-use "$tmp/test.prof")
  fi
  if out=$(limit "$build/bin/nightmonkey" --strict-coverage --stats ${options[@]+"${options[@]}"} --shell "$build/bin/js" "$t" -o "$tmp/out.wasm" 2>&1 &&
    limit wasmtime run "$tmp/out.wasm" 2>&1) &&
    { [ -z "$stats" ] || grep -qF -- "$stats" <<<"$out"; } && has_mir "$mir" <<<"$out"; then
    pass=$((pass + 1))
  else
    fail=$((fail + 1))
    echo "FAIL ${t#"$here"/}"
    echo "$out" | grep -v '^night: ' | head -5
    [ -z "$stats" ] || grep 'AOT-compiled' <<<"$out"
  fi
done
echo "snapshot tests: $pass passed, $fail failed"
[ "$fail" -eq 0 ]
