#!/usr/bin/env bash
# Separate processes for individual checks. Fresh replay imports one exact root.
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export tool="$(lean --print-prefix)/bin/leanchecker"
export LEAN_NUM_THREADS=1
export out=.lake/review
mkdir -p "$out/replay"
test "$(grep -c '^import CredProofs\.' CredProofs.lean)" = 4
if grep -vE '^import CredProofs\.[A-Za-z.]+$' CredProofs.lean; then exit 1; fi
find CredProofs Audit -name '*.lean' | LC_ALL=C sort | sed 's/\.lean$//; s|/|.|g' > "$out/modules"
test "$(grep -c '^CredProofs\.' "$out/modules")" = 421
test "$(grep -c '^Audit\.' "$out/modules")" = 32
jobs=${REPLAY_JOBS:-4}
[[ $jobs =~ ^[1-9][0-9]*$ ]] || exit 2
individual() {
  xargs -P "$jobs" -n 1 bash -c '
    set -eu
    file="$out/replay/$1.log"
    "$tool" -v "$1" > "$file" 2>&1 || { cat "$file"; exit 1; }
    test "$(cat "$file")" = "replaying $1" || { cat "$file"; exit 1; }
    echo "REPLAY PASS $1"' _ < "$out/modules"
}
fresh() {
  "$tool" --fresh -v "$1" > "$out/$2.log" 2>&1 || { tail -40 "$out/$2.log"; return 1; }
  grep -Fx "replaying $1 with --fresh" "$out/$2.log" || return 1
  echo "FRESH PASS $1"
}
# The import-only library root is checked in both fresh runs. An ordinary
# prefix command would schedule all descendants together in one process.
individual & pid=$!
fresh CredProofs integrated & lib=$!
fresh Audit.Release combined & audits=$!
rc=0
for p in "$pid" "$lib" "$audits"; do wait "$p" || rc=1; done
test "$rc" = 0
echo "REPLAY COVERAGE PASS 421 library submodules, 32 audit modules, two fresh roots"
