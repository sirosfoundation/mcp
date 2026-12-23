#!/usr/bin/env bash
# First run lake build, then lake env bash Audit/Architecture/Check.sh.
set -euo pipefail
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
arch=Audit/Architecture
opts=(-j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
bash "$arch/Isolate.sh"
lean "${opts[@]}" "$arch/Inventory.lean" >"$tmp/inventory" || { tail -30 "$tmp/inventory"; exit 1; }
lean "${opts[@]}" "$arch/Provider.lean"
echo 'PASS provider-only local hypotheses for public and issued clients'
lean "${opts[@]}" "$arch/Replacement.lean"
lean "${opts[@]}" "$arch/Exact.lean" | tee "$tmp/exact"
python3 "$arch/Compare.py" "$tmp/inventory" "$tmp/exact"
