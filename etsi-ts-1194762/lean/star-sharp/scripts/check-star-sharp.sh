#!/usr/bin/env bash
# Copyright (c) 2026 The SIROS Foundation
# SPDX-License-Identifier: Apache-2.0
#
# check-star-sharp.sh: the gate of the sharper star analysis (multiplicity d), adapted from
# ../star/scripts/check-star.sh. Exit 0 only when every check passes; 3 when it passes but a
# listed top theorem is still pending (not yet proved: its Statement exists, the theorem does
# not); 1 on any failure.
#   0. headers and size: every .lean file (StarSharp.lean, StarSharp/, scripts/) has an
#      SPDX-License-Identifier line and a Copyright line in its first 10 lines; every StarSharp
#      source has at most $MAXLINES lines (default 250);
#   1. scan: no escape hatch in the project's sources (sorry, admit, axiom, native_decide,
#      implemented_by, extern, unsafe, opaque; comments and strings ignored);
#   2. per-module build: the modules of lean_lib StarSharp in import order, one `lake build` each
#      (so at most one module elaborates at a time), LEAN_NUM_THREADS=2, each under a 90 s hard
#      timeout, inside the memory cap when $CAP is set; FAIL any module whose own build takes over
#      $LIMIT s (default 60). Writes $BUILD/times.tsv (seconds, module, status), slowest first;
#   3. axiom audit (scripts/AxiomAuditStarSharp.lean): every declaration of a StarSharp.* module
#      depends only on propext, Classical.choice, Quot.sound (sorryAx and every other axiom
#      rejected), and `#print axioms` of each top theorem of scripts/tops-star-sharp.txt (one name
#      per line) into the log.
# The required package ../star (by path, unchanged) is built by Lake as a dependency; its own gate
# is ../star/scripts/check-star.sh. No network: GIT_ALLOW_PROTOCOL=file is exported, so Lake
# cannot fetch (the packages are those of the pinned, already-fetched manifest).
# Variables: LIMIT (60), MAXLINES (250), CAP (e.g. "$SCRATCH/capped 12"; empty = no cap),
# FRESH=1 (delete the StarSharp build outputs first).
set -uo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"; cd "$ROOT"
BUILD="$ROOT/.build"; mkdir -p "$BUILD"
LIMIT="${LIMIT:-60}"; MAXLINES="${MAXLINES:-250}"; CAP="${CAP:-}"
export LEAN_NUM_THREADS=2 GIT_ALLOW_PROTOCOL=file
rc=0; pending=0
fail() { echo "FAIL: $*" >&2; rc=1; }

echo "== 0. headers and size (max ${MAXLINES} lines)" >&2
bad=$(python3 -I - "$ROOT" "$MAXLINES" <<'PY'
import os, pathlib, re, sys
root, maxl = pathlib.Path(sys.argv[1]), int(sys.argv[2])
files = [root / 'StarSharp.lean'] if (root / 'StarSharp.lean').exists() else []
for sub in ('StarSharp', 'scripts'):
    for d, _, fs in os.walk(root / sub):
        files += [pathlib.Path(d, x) for x in sorted(fs) if x.endswith('.lean')]
for f in files:
    lines = f.read_text().splitlines()
    head = lines[:10]
    rel = f.relative_to(root)
    if not any(re.search(r'SPDX-License-Identifier:\s*\S', l) for l in head):
        print(f"{rel}: no SPDX-License-Identifier line in the first 10 lines")
    if not any(re.search(r'Copyright \(c\) \d{4}', l) for l in head):
        print(f"{rel}: no Copyright line in the first 10 lines")
    if rel.parts[0] != 'scripts' and len(lines) > maxl:
        print(f"{rel}: {len(lines)} lines > {maxl}: split it")
PY
)
[ -z "$bad" ] || { echo "$bad" >&2; fail "headers or size"; }

echo "== 1. scan" >&2
bad=$(python3 -I - "$ROOT" <<'PY'
import os, pathlib, re, sys
bad = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe|opaque)\b')
root = pathlib.Path(sys.argv[1])
srcs = [root / 'StarSharp.lean'] if (root / 'StarSharp.lean').exists() else []
for d, dirs, files in os.walk(root / 'StarSharp'):
    srcs += [pathlib.Path(d, x) for x in sorted(files) if x.endswith('.lean')]
for f in srcs:
    t = f.read_text()
    t = re.sub(r'/-.*?-/', lambda m: '\n' * m.group(0).count('\n'), t, flags=re.S)
    t = re.sub(r'"(?:\\.|[^"\\])*"', '""', t)
    for i, line in enumerate(t.splitlines(), 1):
        if bad.search(line.split('--', 1)[0]): print(f"{f.relative_to(root)}:{i}: {line.strip()}")
PY
)
[ -z "$bad" ] || { echo "$bad" >&2; fail "escape hatch in StarSharp sources"; }

echo "== 2. per-module build (limit ${LIMIT}s, LEAN_NUM_THREADS=2)" >&2
[ -n "${FRESH:-}" ] && rm -rf .lake/build/lib/lean/StarSharp* .lake/build/ir/StarSharp*
# import order of the StarSharp modules (dependencies first), from the sources
mapfile -t mods < <(python3 -I - "$ROOT" <<'PY'
import os, re, sys
root = sys.argv[1]
imp = re.compile(r'^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)', re.M)
mods = {}
for d, _, files in os.walk(os.path.join(root, 'StarSharp')):
    for x in files:
        if x.endswith('.lean'):
            p = os.path.relpath(os.path.join(d, x), root)[:-5].replace(os.sep, '.')
            t = re.sub(r'/-.*?-/', '', open(os.path.join(d, x)).read(), flags=re.S)
            mods[p] = [m for m in imp.findall(t) if m.startswith('StarSharp.')]
if os.path.exists(os.path.join(root, 'StarSharp.lean')):
    t = open(os.path.join(root, 'StarSharp.lean')).read()
    mods['StarSharp'] = [m for m in imp.findall(t) if m.startswith('StarSharp.')]
done, order = set(), []
def dfs(m):
    if m in done or m not in mods: return
    done.add(m); [dfs(d) for d in sorted(mods[m])]; order.append(m)
for m in sorted(mods): dfs(m)
print('\n'.join(order))
PY
)
: > "$BUILD/times.tsv"
for m in "${mods[@]}"; do
  log="$BUILD/build-$m.log"
  t0=$(date +%s.%N)
  # shellcheck disable=SC2086
  if timeout 90 $CAP lake build "+$m" > "$log" 2>&1; then st=ok; else st=FAIL; fi
  t1=$(date +%s.%N)
  # Lake reports the module's own elaboration time as "Built <mod> (12s)" / "(850ms)"; fall back
  # to the wall time of the whole invocation when the module was already up to date.
  own=$(python3 -I - "$log" "$m" "$t0" "$t1" <<'PY'
import re, sys
log, mod, t0, t1 = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4])
s = None
for line in open(log, errors='replace'):
    m = re.search(r'Built ' + re.escape(mod) + r'(?::\S+)? \((\d+(?:\.\d+)?)(ms|s|m)\)', line)
    if m and not re.search(r'Built ' + re.escape(mod) + r':', line):
        v = float(m.group(1)); s = v / 1000 if m.group(2) == 'ms' else v * 60 if m.group(2) == 'm' else v
print(f"{s if s is not None else t1 - t0:.1f}")
PY
)
  printf '%s\t%s\t%s\n' "$own" "$m" "$st" >> "$BUILD/times.tsv"
  if [ "$st" = FAIL ]; then tail -20 "$log" >&2; fail "lake build +$m (log $log)"; break; fi
  if python3 -I -c "import sys; sys.exit(0 if float(sys.argv[1]) <= float(sys.argv[2]) else 1)" "$own" "$LIMIT"; then :
  else fail "$m took ${own}s > ${LIMIT}s: split it"; fi
done
sort -rn "$BUILD/times.tsv" -o "$BUILD/times.tsv"
echo "   $(wc -l < "$BUILD/times.tsv") modules; slowest: $(head -1 "$BUILD/times.tsv" | tr '\t' ' ')" >&2

if [ $rc = 0 ]; then
  echo "== 3. axiom audit" >&2
  # shellcheck disable=SC2086
  if ! $CAP lake env lean scripts/AxiomAuditStarSharp.lean > "$BUILD/axioms.log" 2>&1; then
    tail -30 "$BUILD/axioms.log" >&2; fail "axiom audit (log $BUILD/axioms.log)"
  else
    grep -o 'axiom audit: .*' "$BUILD/axioms.log" | sed 's/^/   /' >&2
    grep -o 'PENDING: .*' "$BUILD/axioms.log" | sed 's/^/   /' >&2
    grep -q 'PENDING: ' "$BUILD/axioms.log" && pending=1
  fi
fi
[ $rc = 0 ] && [ $pending = 1 ] && { echo "PARTIAL: passed, top theorems pending" >&2; exit 3; }
[ $rc = 0 ] && echo "OK: star-sharp check" >&2
exit $rc
