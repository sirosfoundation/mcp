#!/usr/bin/env bash
# Run after building the baseline and CredProofs.Theory.Append.All.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
python3 Audit/addition_surface.py
lean -j4 -DwarningAsError=true Audit/Addition.lean > .lake/append-inventory.tsv
grep -E '^(CHECKED S|ADDITION PASS)' .lake/append-inventory.tsv
python3 Audit/addition.py .lake/append-inventory.tsv
