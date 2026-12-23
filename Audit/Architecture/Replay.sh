#!/usr/bin/env bash
# Run from the repository root after lake build and lake build +RunAudit.
set -euo pipefail
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
awk 'NF {print "import " $0}' Evidence/Architecture/Roots.txt >"$tmp/ReplayAll.lean"
cat >>"$tmp/ReplayAll.lean" <<'LEAN'
import Lean
open Lean
set_option maxHeartbeats 0
run_meta do
  let env ← getEnv
  let names := ((← IO.FS.readFile "Evidence/Architecture/Modules.txt").splitOn "\n").filter (!·.isEmpty)
  let mut seen : NameSet := {}
  for name in names do
    let m := name.toName
    if seen.contains m || !env.header.moduleNames.contains m then
      throwError "Duplicate or missing module {m}"
    seen := seen.insert m
  logInfo m!"Replay closure includes all {names.length} listed modules"
LEAN
lean -j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  --root="$tmp" -o "$tmp/ReplayAll.olean" "$tmp/ReplayAll.lean"
LEAN_PATH="$tmp:$LEAN_PATH" leanchecker --fresh -v ReplayAll
echo "PASS fresh kernel replay"
