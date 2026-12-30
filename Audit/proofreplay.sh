#!/usr/bin/env bash
# Replay only the additional modules and then the whole proof closure.
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
tool="$(lean --print-prefix)/bin/leanchecker"
lean -j4 -DwarningAsError=true Audit/Reuse.lean
count=0
baseline=0
extra=0
requests=0
logged=0
sha256sum --quiet -c Evidence/CR9Inputs.sha256
sha256sum --quiet -c Evidence/CR10Inputs.sha256
sha256sum --quiet -c Evidence/RequestInputs.sha256
sha256sum --quiet -c Evidence/LoggedInputs.sha256
while IFS= read -r path; do
    module="${path%.lean}"
    module="${module//\//.}"
    "$tool" -v "$module"
    echo "REPLAY PASS $module"
    count=$((count+1))
    if grep -Fqx "$(sha256sum "$path")" Evidence/CR9Inputs.sha256; then
        baseline=$((baseline+1))
    elif grep -Fqx "$(sha256sum "$path")" Evidence/CR10Inputs.sha256; then
        extra=$((extra+1))
    elif grep -Fqx "$(sha256sum "$path")" Evidence/RequestInputs.sha256; then
        requests=$((requests+1))
    else
        grep -Fqx "$(sha256sum "$path")" Evidence/LoggedInputs.sha256
        logged=$((logged+1))
    fi
done < <(LC_ALL=C comm -23 <(find CredProofs -type f -name '*.lean' | LC_ALL=C sort) \
    <(awk -F '\t' '$1 == "file" && $2 ~ /^CredProofs\// {print $2}' Evidence/Statements-CR9-release.sha256 | LC_ALL=C sort))
test "$baseline" = 393
test "$extra" = 17
test "$((baseline+extra))" = 410
test "$requests" = 5
test "$((baseline+extra+requests))" = 415
test "$logged" = 6
test "$count" = 421
"$tool" -v --fresh CredProofs.Results.LoggedRecovery
"$tool" -v --fresh CredProofs.Results.Requests
"$tool" -v --fresh CredProofs.Theory.Append.All
"$tool" -v --fresh CredProofs.Results.VII

"$tool" -v --fresh CredProofs.Results.Concrete
