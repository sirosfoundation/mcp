#!/usr/bin/env bash
# Fail closed on incomplete input or any skipped stage.
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# != 1 || ( $1 != quick && $1 != full ) ]]; then
  echo "usage: ./verify.sh quick|full" >&2
  exit 2
fi
export PYTHONDONTWRITEBYTECODE=1
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-6}"
unset LEAN_PATH LEAN_SRC_PATH PYTHONOPTIMIZE
ulimit -s 65536
begin=$SECONDS
python3 Audit/integrity.py
lean --version
lake --version
python3 --version
bash Audit/check.sh "$1"
echo "BUILD AND CHECKS PASS ($((SECONDS-begin)) seconds)"
if [[ $1 == full ]]; then
  bash Audit/replay.sh
fi
python3 Audit/integrity.py
echo "PAPER A $1 PASS ($((SECONDS-begin)) seconds)"
