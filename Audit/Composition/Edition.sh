#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Run from a checkout with the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/../.."
case "$#" in
    0) replay=false ;;
    1) if [[ "$1" == "--fresh" ]]; then replay=true
       else echo 'Only --fresh is accepted' >&2; exit 2; fi ;;
    *) echo 'Usage: bash Audit/Composition/Edition.sh [--fresh]' >&2; exit 2 ;;
esac
unset LEAN_PATH
lake build
lake build +RunAudit
lake exe audit
lake env bash Audit/Architecture/Check.sh
lake env bash Audit/Composition/Check.sh
lake env bash Vectors/check.sh
lake env bash Vectors/check-selection.sh
if "$replay"; then
    lake env bash Audit/Architecture/Replay.sh
fi
echo 'PASS development edition checks'
