#!/usr/bin/env bash
set -euo pipefail
ulimit -s 65536
sha256sum --quiet -c Evidence/RouteInputs.sha256
lake build CredProofs.Applied.OverlapReuse
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
mkdir -p .lake/review
lean -j3 -DwarningAsError=true Audit/Route.lean > .lake/review/Route.tsv || { tail -25 .lake/review/Route.tsv; exit 1; }
python3 Audit/route.py .lake/review/Route.tsv
