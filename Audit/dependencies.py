"""Cross-check a saved raw Lean audit log and the original dependency controls."""
from collections import Counter
import csv
from pathlib import Path
import subprocess
import sys

E = Path("Evidence")
base = "e6f8c5e0a9d2799ff9ac4a52c249f216ec85ed5c"
def require(b, label):
    if not b:
        raise SystemExit("dependency check failed " + str(label))

def table(log):
    kinds = {"CLOSURE":"REACHED", "BOUNDARY":"BOUNDARY", "LINK":"LINKED"}
    prefixes = {"CredProofs.Applied." + name for name in
                ("HeldReuse.date", "HeldReuse.polynomial", "TaggedReuse.tagged")}
    result = []
    for line in log.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] in ("REQUIRES","EXCLUDES","EXCLUDES_PREFIX","EXCLUDES_MODULE_PREFIX"):
            require(len(p) == 3, line)
            if p[0] == "EXCLUDES" and p[1] in prefixes:
                p[0] = "EXCLUDES_PREFIX"
            result.append(tuple(p))
        elif p[0] in kinds and p[1:2] == ["PASS"]:
            require(len(p) == 4 and p[-1].isdigit(), line)
            result.append((kinds[p[0]],p[2],p[3]))
    return result

def rows(path):
    with open(path) as f:
        return list(csv.DictReader(f, delimiter="\t"))
actual = table(Path(sys.argv[1]).read_text())
expected = [tuple(r.values()) for r in rows(E/"Dependencies.tsv")]
require(actual == expected, "raw log differs from Dependencies.tsv")
counts = Counter(x[0] for x in actual)
require(counts == {"REQUIRES":267,"EXCLUDES":734,"EXCLUDES_PREFIX":995,
                   "EXCLUDES_MODULE_PREFIX":968,"REACHED":42,"BOUNDARY":38,
                   "LINKED":25}, counts)
prior = subprocess.check_output(["git","show",base+":Evidence/Dependencies.tsv"]).decode()
moves = {r["old_name"]:r["new_name"] for r in rows(E/"CR8Moves.tsv")}
for rec in csv.DictReader(prior.splitlines(),delimiter="\t"):
    action,root,value = rec.values()
    if action == "REACHED":
        require(any(a == action and r == root for a,r,v in actual), root)
    else:
        require((action,root,moves.get(value,value)) in actual, rec)
print("DEPENDENCY PASS",len(actual),"rows and all prior controls")
