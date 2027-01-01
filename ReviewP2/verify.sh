#!/usr/bin/env bash
# Run from a fresh checkout. This extension leaves the original release unchanged.
set -euo pipefail
cd "$(dirname "$0")/.."
study=P2
review=ReviewP2
mode=${1:-full}
case "$mode" in
  full|compiled) test "$#" -le 1 ;;
  *) echo "usage: bash $review/verify.sh [full|compiled]" >&2; exit 2 ;;
esac
export LEAN_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE LEAN_PATH LEAN_SRC_PATH
ulimit -s 65536
python3 - "$study" "$review" <<'PY'
import csv, hashlib, sys
from pathlib import Path
study, review = sys.argv[1:]
def check(f,h):
    p = Path(f)
    if p.is_symlink() or not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest() != h:
        raise ValueError(f)
m = Path(review, "Manifest.sha256")
known = {m}
for line in m.read_text().splitlines():
    h,f = line.split('  ',1)
    check(f,h)
    if Path(f) in known:
        raise ValueError('duplicate file '+f)
    known.add(Path(f))
p = Path("Evidence/Integrity.tsv")
check(p, "d5afa8e2fffb6fee004b6951f5781d47bd25539f8c6e187a58d0712c645885dc")
for r in csv.DictReader(p.open(),delimiter="\t"):
    check(r["file"], r["sha256"].replace(":",""))
    if bool(Path(r["file"]).stat().st_mode & 0o111) != bool(int(r["executable"])):
        raise ValueError("mode "+r["file"])
    known.add(Path(r["file"]))
for top in (Path(study), Path(review), Path("CredProofs"), Path("Audit"), Path("Evidence")):
    for f in top.rglob("*"):
        if f.is_symlink() or (not f.is_dir() and f not in known):
            raise ValueError("unexpected "+str(f))
print("Source, evidence and pinned parent integrity passed")
PY
out=".lake/$study-check"
mkdir -p "$out"
lean --version
if [[ $mode == full ]]; then lake build CredProofs; fi
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
strict=(-j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true -DgenCtorIdx=false)
if [[ $mode == full || -f "$out/lib/$study/Verified.olean" ]]; then
  export LEAN_PATH="$PWD/$out/lib:$LEAN_PATH"
fi
if [[ $mode == full ]]; then
  mkdir -p "$out/lib/$study"
  for mod in Domain Native Setup Lower Separation Strict Agreement Recovery Knowledge Deadline Extension Policy Logged Support Checks Verified; do
    echo "checking $study.$mod"
    lean "${strict[@]}" -o "$out/lib/$study/$mod.olean" "$study/$mod.lean"
  done
fi
lean "${strict[@]}" "$review/Scan.lean" > "$out/compiled.tsv"
python3 "$review/audit.py" "$out/compiled.tsv" "$out"
for name in Roots Controls Statements Dependencies Environment Paths Exclusions; do
  cmp "$out/$name.tsv" "$review/Evidence/$name.tsv"
done
if [[ $mode == compiled ]]; then
  echo "Compiled evidence matched. Build and replay were not requested."
  exit 0
fi
set -euo pipefail
ulimit -s 65536
dest="$out"
mkdir -p "$dest"

tool="$(lean --print-prefix)/bin/leanchecker"
export LEAN_NUM_THREADS=1
lean --version
for path in P2/*.lean; do
  mod="P2.$(basename "$path" .lean)"
  "$tool" -v "$mod" > "$dest/$mod.log" 2>&1 || { cat "$dest/$mod.log"; exit 1; }
  test "$(cat "$dest/$mod.log")" = "replaying $mod" || { cat "$dest/$mod.log"; exit 1; }
  echo "PASS $mod"
done
"$tool" --fresh -v P2.Verified > "$dest/fresh.log" 2>&1 || { tail -30 "$dest/fresh.log"; exit 1; }
grep -Fx "replaying P2.Verified with --fresh" "$dest/fresh.log"
echo "FRESH PASS P2.Verified"
