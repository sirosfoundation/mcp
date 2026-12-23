#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from the repository root with lake env bash Audit/Composition/Check.sh.
set -euo pipefail
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
base=Audit/Composition
inspect() {
    local output=$1
    shift
    lean -j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true "$@" \
        > "$tmp/$output.log" || { tail -30 "$tmp/$output.log" >&2; exit 1; }
}
for root in Spec Proofs; do
    inspect "$root" --run "$base/Independence.lean" "$root"
done
inspect cites "$base/Sources.lean"
inspect routes "$base/Routes.lean"
python3 "$base/Check.py" "$tmp"
