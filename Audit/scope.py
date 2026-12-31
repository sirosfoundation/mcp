"""Verify the shipped inventories against the compiled environment and the files on disk."""
import csv
import hashlib
import re
import sys
from collections import Counter
from pathlib import Path


def check(ok, label):
    if not ok:
        raise ValueError(label)


def rows(name):
    with Path("Evidence", name + ".tsv").open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def source(m):
    return Path(m.replace(".", "/") + ".lean")


def digest(data):
    return hashlib.sha256(data).digest().hex(":")


def closure(start, graph):
    seen = {start}
    work = [start]
    while work:
        for dep in graph[work.pop()]:
            if dep not in seen:
                seen.add(dep)
                work.append(dep)
    return seen


scan = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/review/Scan.tsv")
decl, modules, total = {}, set(), ()
for line in scan.read_text().splitlines():
    a = line.split("\t")
    if a[0] == "DECL":
        _, m, k, n, lo, hi, *edges = a
        check(n not in decl, n)
        decl[n] = m, k, int(lo), int(hi), sorted(edges)
    elif a[0] == "MODULE":
        modules.add(a[1])
    elif a[0] == "TOTAL":
        total = tuple(map(int, a[1:]))
    elif line:
        raise ValueError("unexpected scanner output " + line[:120])
check(total == (412, 7183, 7263) and total[:2] == (len(modules), len(decl)), "scan totals")
files = {str(f.with_suffix("")).replace("/", ".") for f in Path("CredProofs").rglob("*.lean")}
files.add("CredProofs")
manifest = rows("Modules")
check(Counter(x["status"] for x in manifest) == {"scoped":22, "absent":97, "same":390}, "file counts")
kept = {x["module"] for x in manifest if x["status"] != "absent"}
check(modules == files == kept, "loaded modules, source files and inventory differ")
imports = {}
for r in manifest:
    m = r["module"]
    f = source(m)
    if r["status"] == "absent":
        check(not f.exists(), m)
        continue
    check(digest(f.read_bytes()) == r["scoped_sha256"], m)
    check((r["baseline_sha256"] == r["scoped_sha256"]) == (r["status"] == "same"), m)
    imports[m] = set()
    for dep in re.findall(r"^import\s+(\S+)", f.read_text(), re.M):
        check(dep in kept or dep.startswith(("Mathlib.", "VCVio.")), dep)
        if dep in kept:
            imports[m].add(dep)
check(closure("CredProofs", imports) == kept, "missing default import")
check(all(v[0] != "CredProofs" for v in decl.values()), "top level must be import-only")
expected = [(n, *decl[n][:4]) for n in sorted(decl)]
check(expected == [(x["name"], x["module"], x["kind"], int(x["start"]), int(x["end"]))
                   for x in rows("ScopeDeclarations")], "declaration inventory")
check(sum(v[1] == "thm" for v in decl.values()) == 2842, "theorem inventory")

forbidden = tuple("CredProofs." + n for n in (
    "Proved.Th.multiuser", "Proved.Prop.afterShows", "Paper.Th.multiuser", "Paper.Prop.afterShows",
    "Applied.AfterShows.", "Applied.RegisteredRows.", "Applied.HolderRelease.", "Theory.Oracle.Multiuser.",
    "Theory.Oracle.Diary.", "Model.Service.", "Security.Holders.Batch.", "Applied.SinglePaid."))
controls = ["CredProofs.Proved.Th.multiuser"] + ["CredProofs.Applied.RegisteredRows." + name
             for name in ("ps", "bbs", "keyed", "multiple")]
check(not any(n.startswith(forbidden) for n in decl), "excluded declaration")
check(all(x[k] not in decl for x in rows("Excluded") for k in ("statement", "theorem")), "excluded roots")
graph = {n: {e[1:] for e in v[-1]} for n, v in decl.items()}
check(all(deps <= decl.keys() for deps in graph.values()), "unowned dependency")


def validate(n, links):
    seen = closure(n, links)
    check(not any(item.startswith(forbidden) for item in seen), "forbidden dependency")
    msg = "".join(f"{x}\t{decl[x][1]}\t{' '.join(decl[x][4])}\n" for x in sorted(seen))
    return len(seen), len({decl[x][0] for x in seen}), digest(msg.encode())


roots = {r["name"]: r for r in rows("Roots")}
check(len(roots) == 443 and sum(r["kind"] == "thm" for r in roots.values()) == 292, "root counts")
for n, r in roots.items():
    check(validate(n, graph) == (int(r["declarations"]), int(r["modules"]), r["typed_graph_sha256"]), n)
    check(r["kind"] == decl[n][1] and r["position"] == f"{source(decl[n][0])}:{decl[n][2]}", n)
# Deliberately pollute a second hop. Never add anything to the Lean environment.
for bad in controls:
    test = graph.copy()
    top = "CredProofs.Applied.HeldReuse.date"
    child = "CredProofs.Security.Concrete.SourceLaw.privacy"
    check(child in closure(top, graph), "negative control needs a real path")
    test[child] = graph[child] | {bad}
    test[bad] = set()
    try:
        validate(top, test)
    except ValueError as ex:
        check(str(ex) == "forbidden dependency", "wrong reason")
    else:
        raise ValueError("undetected control " + bad)


def pin(n, anchor):
    path, line = anchor.replace("#L", ":").split(":")
    check(n in roots and path == str(source(decl[n][0])) and decl[n][2] <= int(line) <= decl[n][3],
          f"link {n} {anchor}")


cases = rows("../Audit/Sanity/Cases")
check(len(cases) == 106 and sum(bool(r["negative"]) for r in cases) == 14, "example counts")
for case in cases:
    for label in ("positive", "negative"):
        if case[label]:
            f, l = case[label].split(":")
            check(Path(f).read_text().splitlines()[int(l)-1].strip(), case["name"])
check({"CredProofs." + ("" if r["name"].startswith("Schemes.") else "Paper.") + r["name"] for r in cases}
      == {r["statement"] for r in rows("Proofs")}, "example coverage")
for r in rows("Proofs"):
    pin(r["theorem"], r["location"])
    check({r["statement"], r["registry"]} <= roots.keys() | {"-"}, r["statement"])
ids = set()
for r in rows("CR10Links"):
    ids.add(r["id"])
    for column, anchor in (("statement","statement_link"), ("theorem","proof_link"), ("registry","registration_link")):
        if r[column] != "-":
            pin(r[column], r[anchor])
check(ids == {k+str(i+1) for k,v in zip("SQTL", (12,7,7,4)) for i in range(v)}, "CR10 coverage")
matrix = rows("AdditionMatrix")
check(len({(r["operation"], r["property"]) for r in matrix}) == 20, "matrix")
for r in matrix:
    check(set(r["baseline_implementations"].split()) <= roots.keys(), r["operation"])
for ending in ("Applied.RegisteredReplay.bound", "Applied.AppliedReplay.keyed"):
    arm = closure("CredProofs." + ending, graph)
    check({"CredProofs.Security.Concrete.NativeRead.qualified",
           "CredProofs.Security.Predicates.Family.reconcile"} <= arm, ending)
headlines = rows("Headlines")
check(len({r["label"] for r in headlines}) == 18, "named environments")
check({r["label"] for r in headlines if r["status"] == "separate"} ==
      {"prop:after-shows", "th:multiuser"}, "reserved headlines")
registered = {(r["statement"], r["theorem"]) for r in rows("Proofs") + rows("Addition")}
for h in headlines:
    if h["status"] == "retained":
        pin(h["implementation"], h["scoped"])
        check((h["statement"], h["implementation"]) in registered, h["label"])
    else:
        check(h["implementation"] not in decl, h["label"])
links = rows("PaperLinks")
check(Counter(x["scope"] for x in links) == {"retained":288, "audit":15, "separate":110}, "paper links")
for r in links:
    if r["scope"] == "separate":
        check(r["scoped"] == "-" and r["reference"] not in decl, r["original"])
    elif r["scope"] == "audit":
        path, line = r["scoped"].split(":")
        check(Path(path).read_text().splitlines()[int(line)-1].strip(), path)
    else:
        pin(r["reference"], r["scoped"])
print("SCOPED PASS 412 modules, 7183 declarations, 443 graphs, 5 rejected injections, 20 cells, 413 links")
