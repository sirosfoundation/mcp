#!/usr/bin/env bash
# Run from the repository root with lake env bash Vectors/check.sh.
set -euo pipefail
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
runner=(lean -j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run Vectors/Run.lean)
"${runner[@]}" > "$tmp/cases"
cmp Vectors/cases.jsonl "$tmp/cases"
"${runner[@]}" --inputs > "$tmp/inputs"
"${runner[@]}" --answers > "$tmp/answers"
python3 Vectors/reference.py < "$tmp/inputs" > "$tmp/independent"
"${runner[@]}" --check "$tmp/independent"
"${runner[@]}" --check "$tmp/answers"
# A reversed order for the overlap pair must fail. Check the reason too.
python3 - "$tmp/independent" > "$tmp/wrong" <<'PY'
import json,sys
for line in open(sys.argv[1], encoding="utf-8"):
    x=json.loads(line)
    if x["id"]=="overlap":
        x["result"][1].reverse()
    print(json.dumps(x))
PY
if "${runner[@]}" --check "$tmp/wrong" > "$tmp/log" 2>&1; then
  echo 'Unexpectedly accepted a reversed polynomial argument order' >&2
  exit 1
fi
grep -Fq 'Mismatch at overlap.' "$tmp/log"
echo 'PASS fixture identity, separate implementation, reversed-order rejection'
