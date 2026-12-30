#!/usr/bin/env bash
# Run after building CredProofs.Results.LoggedRecovery and running Audit/requests.sh.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
ulimit -s 65536
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
sha256sum --quiet -c Evidence/LoggedInputs.sha256
python3 Audit/logged_surface.py
python3 Audit/cr10_links.py
lean -j3 -DwarningAsError=true Audit/Logged.lean
# Use the earlier import order first, preserving the original owners of generated equations.
awk '/^import Lean$/ {print "import CredProofs.Results.Requests"; print "import CredProofs.Results.LoggedRecovery"} {print}' Audit/Addition.lean |
  lean -j3 -DwarningAsError=true --stdin > .lake/logged-inventory.tsv
python3 Audit/request_graph.py .lake/append-inventory.tsv .lake/requests-inventory.tsv
python3 Audit/logged_graph.py .lake/requests-inventory.tsv .lake/logged-inventory.tsv
