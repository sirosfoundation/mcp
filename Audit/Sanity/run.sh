#!/usr/bin/env bash
# Run from the repository root, after lake build CredProofs audit.
set -euo pipefail
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
dest=.lake/build/lib/lean/Audit/Sanity
mkdir -p "$dest"
for mod in Support UnitSample Scalar Composition Private Members Small ServiceTest OracleTests Hidden ReaderDrops Extra Coins Fixed Finite PairTest Boundary Issuers Privacy Native MultipleTest Attribution Rows RowCoins RowChecks Bridge Check; do
    echo "SANITY $mod"
    lean -j3 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
        -o "$dest/$mod.olean" "Audit/Sanity/$mod.lean"
done
python3 Audit/Sanity/finite.py
