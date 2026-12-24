#!/usr/bin/env bash
# Replay only the additional modules and then the whole proof closure.
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
tool="$(lean --print-prefix)/bin/leanchecker"
lean -j4 -DwarningAsError=true Audit/Reuse.lean
count=0
while IFS= read -r path; do
    module="${path%.lean}"
    module="${module//\//.}"
    "$tool" -v "$module"
    echo "REPLAY PASS $module"
    count=$((count+1))
done < <(LC_ALL=C comm -23 <(find CredProofs -type f -name '*.lean' | LC_ALL=C sort) \
    <(awk -F '\t' '$1 == "file" && $2 ~ /^CredProofs\// {print $2}' Evidence/Statements-CR9-release.sha256 | LC_ALL=C sort))
test "$count" = 393
"$tool" -v --fresh CredProofs.Results.VII

"$tool" -v --fresh CredProofs.Results.Concrete
