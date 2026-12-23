#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from the repository root with lake env bash Vectors/check-selection.sh.
set -euo pipefail
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
runner=(lean -j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run Vectors/Select.lean)
python3 Vectors/selection.py inputs | "${runner[@]}" > "$tmp/out"
python3 Vectors/selection.py compare "$tmp/out"
# A missing field is a reader error, distinct from a layout mismatch.
if echo '{"id":"missing","input":{}}' | "${runner[@]}" >"$tmp/bad" 2>&1; then
    echo 'Unexpectedly accepted a malformed input' >&2
    exit 1
fi
grep -Fq 'Expected six input fields for missing' "$tmp/bad"
echo 'PASS malformed input rejection'
