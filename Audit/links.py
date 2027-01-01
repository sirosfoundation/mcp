"""Verify declaration links and the migration record against the compiled library.
Optionally check the occurrences against a read-only checkout of the input draft.
"""
from pathlib import Path
from hashlib import sha256
from collections import Counter
import csv
import re
import sys


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).digest().hex(":")


def rows(name):
    with open("Evidence/" + name + ".tsv", newline="") as f:
        data = list(csv.DictReader(f, delimiter="\t"))
    check(data and all(None not in row and all(row.values()) for row in data), name)
    return data


def pinned(name, expected):
    check(digest(Path("Evidence", name+".tsv").read_bytes()) == expected, name)
    return rows(name)


revisions = pinned("Sources", "35:43:00:6b:7e:41:8a:e9:b8:9d:34:bd:43:ad:22:a6:8f:4e:d3:48:55:81:21:53:6c:03:53:16:70:b0:16:2e")
inputs = pinned("DraftInputs", "26:3c:c2:16:3b:bc:55:08:6a:4d:24:98:50:8b:57:e9:d5:3e:ce:6d:f8:af:08:7c:ba:c9:6e:02:79:af:a0:ab")
migration = pinned("Migration", "7b:bd:2f:1d:48:74:4d:f7:ad:28:c2:fd:4e:03:62:33:e5:63:69:e9:7a:e8:28:58:34:c2:b7:e7:af:7d:a5:b6")
compiled = {}
for line in (Path(sys.argv[1])/"Scan.tsv").read_text().splitlines():
    a = line.split("\t")
    if a[0] == "DECL":
        _, module, kind, n, lo, hi, *_ = a
        if int(lo):
            compiled[n] = (kind, module.replace(".", "/")+".lean:"+lo+"-"+hi)
catalog = rows("EntryPoints")
roots = {x["name"] for x in rows("Roots")}
index = {(r["id"],r["name"]):r["role"] for r in catalog}
check(len(catalog) == len(index) == 422, "locations")
for r in catalog:
    n = r["name"]
    check(n in roots and compiled[n] == (r["kind"],r["location"]), n)
    check(r["study"] in {"Baseline","P1","P2"}, r["study"])
    filename, span = r["location"].split(":")
    lo, hi = map(int,span.split("-"))
    check(0 < lo <= hi <= len(Path(filename).read_text().splitlines()), n)
for r in rows("Results"):
    check(index[(r["id"],r["declaration"])] == "result", r["id"])
    for k in ("alias","statement"):
        if r[k] != "-":
            check((r["id"],r[k]) in index, (r["id"],k))
targets = {f"R{i}" for i in range(1,11)} | {f"D{i}" for i in range(1,12)} | {"R9-O"}
extra = targets | {"X1","X2"}
check({r["id"] for r in catalog if r["study"] != "Baseline"} == extra, "entries")
for code in targets:
    check(any(i == code and role == "primary" for (i,n),role in index.items()), code)
for k,n in [("R4","ReplayExtension.loggedTransfer"),("R5","ReplayExtension.openingTransfer"),
            ("R8","ReplayApplications.ps"),("R8","ReplayApplications.bbs"),
            ("R9","BirthWindow.ps"),("R9","BirthWindow.bbs"),
            ("R9-O","BirthWindow.psOpening"),("R9-O","BirthWindow.bbsOpening"),
            ("D7","DateDomain.Provider.contrast"),("D10","DateDomain.Provider.loggedAddition")]:
    check(index[(k,"CredProofs."+n)] == "primary", k)
claims = rows("ClaimMap")
by_name = {r["claim"]:r for r in claims}
base = {r["claim"]:r for r in rows("Correspondence")}
check(len(claims) == len(by_name) == 51 and by_name.keys() == base.keys() | extra, "claim coverage")
for k,r in by_name.items():
    check(set(r["entry_ids"].split()) <= {v[0] for v in index}, k)
    check(r["mechanization"] in {"Direct theorem","Derived corollary","Mathematical argument","External obligation"}, k)
    if r["mechanization"] == "Derived corollary":
        check(r["remaining_inference"] != "-", k)
    if k in base:
        for a,b in (("mechanization","mechanization"),("entry_ids","evidence_ids"),
                    ("scope","finding"),("premises","assumptions"),("remaining_inference","remaining_inference")):
            check(r[a] == base[k][b], k+"/"+a)
    else:
        check(r["entry_ids"] == k, k)
        check((r["study"],r["model"]) == (("P2","Independent setup") if k[0] == "D" or k == "X2"
              else ("P1","Shared oracle")), k)
check(by_name["R9-O"]["mechanization"] == "Derived corollary", "inclusion")
check(len(inputs) == 22 and sum(int(r["occurrences"]) for r in inputs) == 314, "draft input coverage")
check(Counter(r["source"] for r in migration) == {"paper":314,"P1":51,"P2":41}, "migration totals")
files = {r["from_module"]:r["to_module"] for r in rows("StudySources")}
paper = []
for r in migration:
    name = r["name"]
    path, span = r["old_target"].split(":")
    if r["source"] == "paper":
        paper.append((r["occurrence"],r["old_target"]))
    if name == "audit":
        check(r["new_location"] == r["old_target"] and path.startswith("Audit/"), name)
        check(Path(path).read_text().splitlines()[int(span)-1].strip(), path)
        continue
    check(r["new_location"] == compiled[name][1], name)
    newpath, dst = r["new_location"].split(":")
    if r["source"] == "paper":
        lo, hi = map(int,dst.split("-"))
        check(newpath == path and (lo <= int(span) <= hi or
              (r["mode"] == "docstring" and lo == int(span)+1)), r)
    elif r["mode"] == "span corrected":
        check(name == "CredProofs.CR10Review.unrestrictedSeparation" and
              newpath == path and span == "28-35" and dst == "28-34", name)
    else:
        m = path[:-5].replace("/",".")
        check(files[m].replace(".", "/") + ".lean" == newpath and span == dst, name)
check(len(set(x[1] for x in paper)) == 192, "draft targets")
if len(sys.argv) > 2:
    draft = Path(sys.argv[2])
    seen, headline = [], {}
    for item in inputs:
        f = item["input"]
        data = (draft/f).read_bytes()
        check(digest(data) == item["sha256"], f)
        text = data.decode()
        if f == "main.tex":
            check(revisions[0]["commit"] in text, "draft citation")
            check(["main.tex"]+[c+".tex" for c in re.findall(r"\\input\{([^}]+)\}", text)]
                  == [t["input"] for t in inputs], "active inputs")
        previous = len(seen)
        for m in re.finditer(r"\\(mcpproof|auditproof|routeproof)\s*\{([\w./-]+)\}\s*\{(\d+)\}",text):
            p = {"mcpproof":"CredProofs/","auditproof":"Audit/","routeproof":"CredProofs/Applied/"}[m[1]]
            seen.append((f+":"+str(text.count("\n",0,m.start())+1),p+m[2]+".lean:"+m[3]))
        check(len(seen)-previous == int(item["occurrences"]), f)
        for i,line in enumerate(text.splitlines(),1):
            m = re.search(r"\\begin\{(theorem|proposition|lemma|corollary)\}.*?\\label\{(.*?)\}",line)
            if m:
                check(m[2] not in headline, m[2])
                headline[m[2]] = f+":"+str(i)
    check(paper == seen and len(headline) == 18, "draft link sequence")
    check(all(by_name[k]["draft_anchor"] == v for k,v in headline.items()), "draft labels")
    print("SOURCE PASS 22 manuscript sources, 18 labels, 314 occurrences and 192 targets")
print("LINKS PASS 51 crosswalk rows, 422 checked entry locations, 406 migration records")
