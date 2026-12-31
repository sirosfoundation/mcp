#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
tool="$(lean --print-prefix)/bin/leanchecker"
files=(CredProofs/Applied/Route*.lean CredProofs/Applied/OverlapReuse.lean)
test "${#files[@]}" -eq 10
for f in "${files[@]}"; do
  mod="${f%.lean}"
  "$tool" -v "${mod//\//.}"
done
"$tool" --fresh -v CredProofs.Applied.OverlapReuse
echo 'FRESH PASS CredProofs.Applied.OverlapReuse'
