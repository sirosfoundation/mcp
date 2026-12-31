#!/usr/bin/env bash
# Every module alone, then a single fresh replay of the entire import closure.
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export tool="$(lean --print-prefix)/bin/leanchecker"
mkdir -p .lake/review/replay
# The top-level file has only imports. A bare prefix in normal mode
# would reschedule all descendants. Check the root with --fresh below.
test "$(grep -c '^import CredProofs\.' CredProofs.lean)" = 3
if grep -vE '^import CredProofs\.[A-Za-z.]+$' CredProofs.lean; then exit 1; fi
while read -r p; do
  m="${p%.lean}"
  echo "${m//\//.}"
done < <(find CredProofs -name '*.lean' | LC_ALL=C sort) > .lake/review/modules
test "$(wc -l < .lake/review/modules)" = 411
xargs -P "${REPLAY_JOBS:-4}" -n 1 bash -c '
 set -eu
 "$tool" -v "$1" > ".lake/review/replay/$1.log" 2>&1 || { cat ".lake/review/replay/$1.log"; exit 1; }
 echo "REPLAY PASS $1"' _ < .lake/review/modules
"$tool" --fresh -v CredProofs > .lake/review/integrated.log 2>&1 || { tail -40 .lake/review/integrated.log; exit 1; }
tail -3 .lake/review/integrated.log
echo "FRESH PASS CredProofs"
