#!/usr/bin/env bash
# Run after building CredProofs.Results.Requests and running Audit/addition.sh.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
sha256sum --quiet -c Evidence/RequestInputs.sha256
python3 Audit/request_surface.py
lean -j3 -DwarningAsError=true Audit/Requests.lean
# Use the same declaration and axiom collector. Load the new root last so
# duplicate generated equations retain their original owner in the dump.
awk '/^import Lean$/ {print "import CredProofs.Results.Requests"} {print}' Audit/Addition.lean |
  lean -j3 -DwarningAsError=true --stdin > .lake/requests-inventory.tsv
python3 Audit/addition.py .lake/append-inventory.tsv
python3 Audit/request_graph.py .lake/append-inventory.tsv .lake/requests-inventory.tsv
