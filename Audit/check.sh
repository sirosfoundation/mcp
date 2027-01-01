#!/usr/bin/env bash
# Run from the repository root. Full also builds the audit root.
set -euo pipefail
ulimit -s 65536
export PYTHONDONTWRITEBYTECODE=1
mode=${1:-full}
case "$mode" in quick|full) ;; *) exit 2 ;; esac
lake build CredProofs
python3 Audit/layers.py
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
dest=.lake/build/lib/lean/Audit
mkdir -p "$dest" .lake/review
out=.lake/review
for name in Scan Concrete Reuse PaperAReview Addition Requests Logged Route Studies; do
  lean -j3 -DwarningAsError=true -o "$dest/$name.olean" "Audit/$name.lean" > "$out/$name.tsv" || { tail -20 "$out/$name.tsv"; exit 1; }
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
python3 Audit/route.py "$out/Route.tsv"
python3 Audit/route.py "$out/Scan.tsv" --integrated
python3 Audit/correspondence.py "$out"
python3 Audit/provenance.py
python3 Audit/studies.py "$out"
python3 Audit/links.py "$out"
python3 Audit/anonymity.py
if [[ $mode == full ]]; then
  bash Audit/Sanity/run.sh
  lean -j3 -DwarningAsError=true -o "$dest/Release.olean" Audit/Release.lean > "$out/Release.tsv" || { tail -20 "$out/Release.tsv"; exit 1; }
  lean -j2 -DwarningAsError=true --stdin <<'LEAN'
import Audit.Release
open Lean in
run_meta do
  let env ← getEnv
  let mut found := false
  for i in [:env.header.moduleNames.size] do
    if env.header.moduleNames[i]! == `Audit.Release then
      found := true
      unless env.header.moduleData[i]!.constNames.isEmpty do
        throwError "audit driver must have no declarations"
  unless found do throwError "missing audit driver"
LEAN
  python3 Audit/coverage.py
fi
