#!/usr/bin/env bash
# Run from the repository root with the pinned packages installed.
set -euo pipefail
ulimit -s 65536
export PYTHONDONTWRITEBYTECODE=1
lake build CredProofs
python3 Audit/layers.py
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/review
out=.lake/review
for name in Scan Concrete Reuse PaperAReview Addition Requests Logged; do
  lean -j3 -DwarningAsError=true "Audit/$name.lean" > "$out/$name.tsv" || { tail -20 "$out/$name.tsv"; exit 1; }
  tail -1 "$out/$name.tsv"
done
awk '/^import Lean$/ {print "import CredProofs.Results.Requests"} {print}' Audit/Addition.lean |
  lean -j3 -DwarningAsError=true --stdin > "$out/request.tsv"
awk '/^import Lean$/ {print "import CredProofs.Results.Requests"; print "import CredProofs.Results.LoggedRecovery"} {print}' Audit/Addition.lean |
  lean -j3 -DwarningAsError=true --stdin > "$out/logged.tsv"
python3 Audit/addition.py "$out/Addition.tsv"
python3 Audit/request_graph.py "$out/Addition.tsv" "$out/request.tsv"
python3 Audit/logged_graph.py "$out/request.tsv" "$out/logged.tsv"
python3 Audit/scope.py "$out/Scan.tsv"
python3 Audit/controls.py "$out"
python3 Audit/anonymity.py
