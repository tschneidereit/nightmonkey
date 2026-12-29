#!/usr/bin/env bash
# Run the tests for the snapshot flow (tests/snapshot/*.js): compile each with
# `nightmonkey` and run the resulting module in Wasmtime, which calls the
# test's `main()`. A test passes if all its scripts are compiled
# (`--strict-coverage`) and the module exits with 0. If it has a line
# `// stats: <text>`, `nightmonkey --stats` must also print `<text>`. Options in
# a line `// options: <options>` are passed to `nightmonkey`. Compiling
# and running a test may each take two minutes.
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
for t in "$here"/tests/snapshot/*.js; do
  stats=$(sed -n 's|^// stats: ||p' "$t")
  read -ra options < <(sed -n 's|^// options: ||p' "$t")
  if out=$(limit "$build/bin/nightmonkey" --strict-coverage --stats ${options[@]+"${options[@]}"} --shell "$build/bin/js" "$t" -o "$tmp/out.wasm" 2>&1 &&
    limit wasmtime run "$tmp/out.wasm" 2>&1) &&
    { [ -z "$stats" ] || grep -qF -- "$stats" <<<"$out"; }; then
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
