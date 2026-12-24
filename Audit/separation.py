"""Trace CR-9 in the Lean ownership dump and check the paper link destinations.

Run from the root after Audit/inventory.py on the same dump. A value edge
is a constant in the declaration body that is absent from its type.
"""
from pathlib import Path
import csv
import sys


def require(ok, detail):
    if not ok:
        raise SystemExit("separation check failed " + str(detail))


def table(name):
    with (Path("Evidence") / (name + ".tsv")).open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


owner, edges = {}, {}
lines = Path(sys.argv[1]).read_text().splitlines()
require(lines.count("INVENTORY 9061") == 1, "inventory footer")
for line in lines:
    if line.startswith("ENTRY\t"):
        _, module, n, origin, *deps = line.split("\t")
        dep = {x[1:]: x[0] for x in deps if x}
        require(owner.setdefault(n, origin) == origin and edges.setdefault(n, dep) == dep, n)
require(len(owner) == 8845, "distinct declaration count")
T = "CredProofs.Theory.Reuse.Separation."
M = "CredProofs.Model.Examples.Separation."
goal = "CredProofs.Paper.Prop.knowledgeSeparation"
root = T + "knowledgeSeparation"
require(edges[root][goal] == "t", "underlying proposition")
for theorem, needed in (
    ("knowledgeSeparation", "inhabited coverage binding reliable setup accurate old_zero "
                            "core_complete core_private component_zero accepted miss_one failure"),
    ("miss_one", "accepted"),
    ("failure", "miss_one"),
):
    for sub in needed.split():
        require(edges[T + theorem].get(T + sub) == "v", (theorem, sub))

seen, pending = {root}, [root]
while pending:
    for name in edges[pending.pop()]:
        if name not in seen:
            seen.add(name)
            pending.append(name)
for name in "c f request ms auth decode side inst good prior coreSim sim whole component submit".split():
    require(M + name in seen, name)
for name in seen:
    require(name != "CredProofs.Paper.Ex.honestOnly" and not owner[name].startswith(tuple(
        "CredProofs." + p for p in ("Theory.Reuse.Masked", "Schemes.", "Security.",
                                    "Applied.", "Paper.Concrete."))), name)
print("SEPARATION PASS", len(seen), "declarations in closure")

proofs = {r["statement"]: r for r in table("Proofs")}
require(proofs[goal]["theorem"] == root and proofs["CredProofs.Paper.Ex.honestOnly"]["theorem"]
        == "CredProofs.Theory.Reuse.Masked.honest_only", "registrations")
require([r["draft"].split() for r in table("Targets") if r["id"] == "E11"] ==
        [["CredProofs.Paper.Ex.honestOnly", goal]], "E11")
links = table("ProofLinks")
require([r["occurrence"] for r in links] == [f"L{i:03}" for i in range(1,397)], "link coverage")
require([r for r in links if r["flagged"] == "yes"] == table("LinkReview"), "review links")
require({r["occurrence"]: r["file_line"] for r in links if r["declaration"] == root} ==
        {"L077": "replacement.tex:308", "L330": "annexes/evidence.tex:46"}, "VI.D destinations")
for key, nc, sc, count in (("ProofLinks","declaration","source_line",268),
                           ("ProofPorts","name","local_location",775),
                           ("Provenance","name","local_location",290)):
    destinations = set()
    for row in table(key):
        require(len(row[nc].split()) == len(row[sc].split()), row[nc])
        for name, loc in zip(row[nc].split(), row[sc].split()):
            if not loc.startswith("CredProofs/"):
                continue
            path, index = loc.split(":")
            mod = path.removesuffix(".lean").replace("/",".")
            line = Path(path).read_text().splitlines()[int(index)-1]
            lean = name if name in owner else "_private." + mod + ".0." + name
            require(owner.get(lean) == mod and name.split(".")[-1] in line, (loc,name))
            destinations.add(name)
    require(len(destinations) == count, key)
    print("DESTINATIONS PASS", key, count)
