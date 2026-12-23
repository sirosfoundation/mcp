#!/usr/bin/env bash
# Run from the repository root with lake env bash Audit/Architecture/Isolate.sh.
set -euo pipefail
root=$PWD
evidence=$root/Evidence/Architecture
audit=$root/Audit/Architecture
tmp=$(mktemp -d)
trap 'python3 -c "import shutil,sys;shutil.rmtree(sys.argv[1])" "$tmp"' EXIT
objects=${1:-$root/.lake/build/lib/lean}
python3 - "$objects" "$tmp" "$evidence" <<'PY'
from pathlib import Path
import os,shutil,subprocess,sys
objects,scratch,ev=map(lambda s:Path(s).resolve(),sys.argv[1:])
isolated=scratch/'objects'
modules=(ev/'SpecModules.txt').read_text().splitlines()
paths=[]
lean=Path(subprocess.check_output(['lean','--print-prefix'],text=True).strip()).resolve()
for name in modules:
 stem=Path(*name.split('.'))
 assert (objects/stem.with_suffix('.olean')).is_file(),name
 for tail in ['.olean','.olean.server','.olean.private','.ir','.ilean']:
  src=(objects/stem).with_suffix(tail)
  if src.is_file():
   dst=isolated/src.relative_to(objects)
   dst.parent.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(src,dst)
for x in os.environ['LEAN_PATH'].split(':'):
 if not x:continue
 p=Path(x).resolve()
 if p.is_relative_to(lean) or '/.lake/packages/' in str(p):
  for root in ('Lib','Socket','Spec','Proofs','Applications','Bridges','DeviceBinding','Verification','Paper'):
   if (p/root).exists() or (p/(root+'.olean')).exists(): raise SystemExit('first party library in dependency path')
  paths.append(p)
assert paths and len(modules)==len(set(modules))>0
(scratch/'path').write_text(os.pathsep.join(map(str,[isolated,*paths]))+'\n')
print(f'Physical isolation, {len(modules)} modules. Pinned dependencies and toolchain only.')
PY
cd "$tmp"
export LEAN_PATH=$(cat "$tmp/path")
opts=(-j4 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true)
lean "${opts[@]}" --run "$audit/Isolation.lean" "$tmp/path" "$evidence/SpecModules.txt" "$evidence"
lean "${opts[@]}" "$audit/IsolatedRecovery.lean"
lean "${opts[@]}" "$audit/SpecOnly.lean"
