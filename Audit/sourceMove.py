"""Verify the application move against its checked local control. Run from the repository root."""
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

base = "f33e38c1ec0086d6e09ed2426403b8ef3599cc03"
def git(*args):
    return subprocess.check_output(["git", *args])

def require(ok, *info):
    if not ok:
        raise SystemExit("FAIL " + " ".join(map(str, info)))

def path(mod):
    return mod.replace(".", "/") + ".lean"

indices = {"IV", "V", "VI", "VII", "Concrete"}
with Path("Evidence/Move.tsv").open(newline="") as src:
    rows = list(csv.DictReader(src, delimiter="\t"))
moves = {r["original"].split(".")[-1] for r in rows} - indices
require(len(moves)==46 and len(rows)==51, "inventory")
oldset = set(git("ls-tree", "-r", "--name-only", base, "--", "CredProofs/Results").decode().splitlines())
require(oldset == {path(r["original"]) for r in rows}, "original full set")
require(not git("ls-tree","-r","--name-only",base,"--","CredProofs/Applied"),"prior application modules")
newset = {str(f) for branch in ("Applied", "Results") for f in Path("CredProofs", branch).rglob("*.lean")}
require(newset == {path(r["current"]) for r in rows}, "successor full set")
patch = git("diff", "-M", "--name-status", base, "--", "CredProofs").decode().splitlines()
changed = {}
for row in patch:
    cols=row.split("\t")
    key=cols[1]
    require(key not in changed, key)
    changed[key]=cols
sub=re.compile(r"\bResults\.(?:"+"|".join(sorted(moves))+r")\b")
total=0
print("original\tcurrent\tdiff\tlines\tchanged_lines\tlocations\tcheck")
for row in rows:
    a,b=path(row["original"]),path(row["current"])
    group=Path(a).stem
    require(a==f"CredProofs/Results/{group}.lean",a)
    require(b==(a if group in indices else f"CredProofs/Applied/{group}.lean"), b)
    old=git("show",base+":"+a)
    new=Path(b).read_bytes()
    require(sha256(old).hexdigest()==row["before"] and sha256(new).hexdigest()==row["after"],a,"digest")
    status=changed.pop(a,None)
    if a!=b:
        require(status and re.fullmatch(r"R[0-9]{3}",status[0]) and status[1:]==[a,b],a,"rename")
    elif group in {"VII","Concrete"}:
        require(status==["M",a],a,"index references")
    else:
        require(status is None and old==new,a,"unchanged index")
    x,y=old.decode().splitlines(True),new.decode().splitlines(True)
    require(len(x)==len(y),a,"line count")
    changes=[]
    for i,(l,r) in enumerate(zip(x,y),1):
        want=sub.sub(lambda hit:"Applied."+hit[0].split(".",1)[1],l)
        require(want==r,a,i,"unexpected edit")
        if l==r:
            continue
        require(not any(t in l for t in ('--','/-','"')),a,i,"non-code change")
        if not l.startswith(("import ","namespace ","end ","open ","export ")):
            require(all(l[m.end():].startswith(".") for m in sub.finditer(l)),a,i,"unqualified")
        changes.append(str(i))
    total+=len(changes)
    print(a,b,status[0] if status else "=",len(x),len(changes),",".join(changes),"exact",sep="\t")
require(not changed,"unexpected files",changed)
print(f"Verified 46 module moves, 2 index updates, 3 unchanged indices, {total} changed lines.",file=sys.stderr)
