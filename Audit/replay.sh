#!/usr/bin/env bash
# Run from the repository root, after building CredProofs. Lean 4.36.0.
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
tool="$(lean --print-prefix)/bin/leanchecker"
count=0
while IFS= read -r path; do
    module="${path%.lean}"
    module="${module//\//.}"
    "$tool" -v "$module"
    echo "REPLAY PASS $module"
    count=$((count+1))
done < <(find CredProofs -type f -name '*.lean' | LC_ALL=C sort)
test "$count" = 72
"$tool" -v --fresh CredProofs
