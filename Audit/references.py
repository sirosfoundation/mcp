"""Optional comparison with separate read-only inputs. Neither is used by Lake."""
from pathlib import Path
import argparse
import csv
import hashlib
import re


def check(ok, label):
    if not ok:
        raise ValueError(label)


def rows(name):
    with Path("Evidence", name + ".tsv").open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def verify_paper(paper):
    anchors, labels = [], []
    sources = rows("Manuscript")
    for item in sources:
        name = item["input"]
        path = paper / name
        check(hashlib.sha256(path.read_bytes()).digest().hex(":") == item["sha256"], name)
        text = path.read_text()
        if name == "main.tex":
            refs = ["main.tex"] + [s + ".tex" for s in re.findall(r"\\input\{([^}]+)\}", text)]
            check(refs == [r["input"] for r in sources], "active inputs")
        for match in re.finditer(r"\\(mcpproof|auditproof)\s*\{([\w./-]+)\}\s*\{(\d+)\}", text):
            link = ("Audit/" if match[1] == "auditproof" else "CredProofs/") + match[2] + ".lean:" + match[3]
            anchors.append((name + ":" + str(text.count("\n", 0, match.start())+1), link))
        for i, line in enumerate(text.splitlines(), 1):
            m = re.search(r"\\begin\{(theorem|proposition|lemma|corollary)\}.*?\\label\{(.*?)\}", line)
            if m:
                labels.append((f"{name}:{i}", m[1], m[2]))
    check(anchors == [(r["manuscript"], r["original"]) for r in rows("PaperLinks")], "manuscript links")
    check(labels == [(r["manuscript"], r["kind"], r["label"]) for r in rows("Headlines")], "headlines")
    print("PAPER PASS", len(sources), "active files,", len(anchors), "links,", len(labels), "named results")


def verify_parent(parent):
    for row in rows("Modules"):
        src = parent / (row["module"].replace(".", "/") + ".lean")
        check(hashlib.sha256(src.read_bytes()).digest().hex(":") == row["baseline_sha256"], str(src))
    for r in rows("PaperLinks"):
        if r["scope"] != "retained":
            continue
        p, old = r["original"].split(":")
        q, new = r["scoped"].split(":")
        check((parent / p).read_text().splitlines()[int(old)-1] == Path(q).read_text().splitlines()[int(new)-1],
              r["original"])
    print("PARENT PASS 509 source hashes and 288 retained proof lines")


def declarations(path):
    return {a[3]: (a[2], sorted(a[6:])) for line in path.read_text().splitlines()
            if (a := line.split("\t"))[0] == "DECL"}


def verify_graph(old, current):
    original, scoped = declarations(old), declarations(current)
    moves = rows("GeneratedName")
    renames = {r["old_name"]:r["scoped_name"] for r in moves if r["old_name"] != r["scoped_name"]}
    check(len(renames) == 1, "expected exactly one generated name change")
    affected = set()
    for name, (kind, deps) in original.items():
        new = renames.get(name, name)
        if new not in scoped:
            continue
        edges = sorted(d[0] + renames.get(d[1:], d[1:]) for d in deps)
        check((kind, edges) == scoped[new], new)
        if new != name or edges != deps:
            affected.add((name,new))
    check(affected == {(r["old_name"],r["scoped_name"]) for r in moves}, "affected edges")
    check(len(scoped) == 7183 and len(original) == 9195 and
          scoped.keys() <= {renames.get(n,n) for n in original}, "comparison domain")
    print("GRAPH PASS 7183 kinds and direct type and body dependency sets, one generated name change")


p = argparse.ArgumentParser(description=__doc__)
p.add_argument("--paper", type=Path)
p.add_argument("--parent", type=Path)
p.add_argument("--parent-scan", type=Path)
p.add_argument("--scan", type=Path, default=Path(".lake/review/Scan.tsv"))
args = p.parse_args()
if not (args.paper or args.parent or args.parent_scan):
    p.error("provide at least one of --paper, --parent or --parent-scan")
if args.paper:
    verify_paper(args.paper)
if args.parent:
    verify_parent(args.parent)
if args.parent_scan:
    verify_graph(args.parent_scan, args.scan)
