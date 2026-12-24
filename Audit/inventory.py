"""Reproduce the two inventory tables from the output of Audit/Inventory.lean."""
from collections import defaultdict
import csv
from pathlib import Path
import re
import sys

def require(test, label):
    if not test:
        raise SystemExit("inventory failed " + str(label))

E = Path("Evidence")
N = "CredProofs."
audit = Path("Audit/Reuse.lean").read_text().split("namespace Boundary")[1]
def tokens(label):
    src = audit.split("let " + label + " := [", 1)[1].split("]", 1)[0]
    return tuple(N + x for x in re.findall('"([^" ]+)"', src))
groups = {k: tokens(t) for k,t in (("ps","ps"),("bbs","bbs"),("keyed","sharp"))}
def belongs(n,k):
    return n.startswith(groups[k]) or (n.startswith("_private.") and
        any("." + name in n for name in groups[k]))

emissions = defaultdict(list)
owner, edges = {}, {}
lines = Path(sys.argv[1]).read_text().splitlines()
require(lines.count("INVENTORY 9061") == 1, "incomplete dump")
for line in lines:
    if not line.startswith("ENTRY\t"):
        continue
    _,m,n,o,*ds = line.split("\t")
    require(m not in emissions[n], n)
    emissions[n].append(m)
    deps = {d[1:] for d in ds if d}
    require(owner.setdefault(n,o) == o and edges.setdefault(n,deps) == deps, n)
require(len(owner) == 8845 and sum(map(len,emissions.values())) == 9061, "module entries")
require(all(o in emissions[n] for n,o in owner.items()), "unresolved owner")
def reach(seeds):
    seen = set(seeds)
    pending = list(seeds)
    while pending:
        for name in edges[pending.pop()]:
            if name not in seen:
                pending.append(name)
                seen.add(name)
    return seen

src = {k:{n for n in edges if belongs(n,k) or any(belongs(m,k) for m in emissions[n])}
       for k in groups}
closed = {k:reach(s) for k,s in src.items()}
with (E/"Dependencies.tsv").open() as f:
    bounds = {r["root"]:int(r["value"]) for r in csv.DictReader(f, delimiter="\t")
              if r["action"] == "BOUNDARY"}
for k in groups:
    require(len(closed[k]) == bounds["all-"+k], k)
    for n in closed[k]:
        require(all(o == k or not (belongs(n,o) or belongs(owner[n],o)) for o in groups), (k,n))
for root,count in bounds.items():
    if not root.startswith("all-"):
        require(len(reach([root])) == count, root)

def table(file, header, rows):
    content = "\n".join("\t".join(r) for r in [header,*rows]) + "\n"
    if sys.argv[2:] == ["--write"]:
        (E/file).write_text(content)
    require(content == (E/file).read_text(), file)
    print("INVENTORY PASS",file,len(rows))

inventory = []
for k in groups:
    for n in sorted(src[k]):
        direct = {a for a in edges[n] if n != a and (belongs(a,k) or belongs(owner[a],k))}
        other = [o for o in groups if o != k and n in closed[o]]
        flag = "direct" if direct else "leaf"
        if not (belongs(n,k) or belongs(owner[n],k)):
            flag = "neutral duplicate"
        inventory.append((k,n,owner[n],flag,str(len(direct)),",".join(other) or "-",
                          ",".join(sorted(m for m in emissions[n] if belongs(m,k))) or "-"))
table("CoreInventory.tsv",("group","name","owner","classification","same_group_inputs",
      "also_seen_by","emitting_group_modules"),inventory)
duplicates = [(n,owner[n],str(len(ms)),",".join(sorted(ms))) for n,ms in sorted(emissions.items())
              if len(ms)>1]
table("DuplicateEmissions.tsv",("name","owner","count","all_emitting_modules"),duplicates)
