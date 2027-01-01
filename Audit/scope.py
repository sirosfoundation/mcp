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
check(total == (454, 8007, 8096) and total[:2] == (len(modules), len(decl)), "scan totals")
files = {str(f.with_suffix("")).replace("/", ".") for f in Path("CredProofs").rglob("*.lean")}
files.add("CredProofs")
manifest = rows("Modules")
check(len(manifest) == len(modules) == 454, "module inventory")
check(Counter(x["origin"] for x in manifest) == {"P0":411, "P1":10, "P0+import":1,
       "Study1":15, "Study2":16, "Inclusion":1}, "file counts")
kept = {x["module"] for x in manifest}
check(modules == files == kept, "loaded modules, source files and inventory differ")
previous = rows("Previous/Modules")
check(Counter(x["status"] for x in previous) == {"scoped":22, "absent":97, "same":390}, "P0 counts")
for r in previous:
    check((r["module"] in kept) == (r["status"] != "absent"), r["module"])
    if r["status"] != "absent":
        check((r["baseline_sha256"] == r["scoped_sha256"]) == (r["status"] == "same"), r["module"])
prior = {r["module"]:r["scoped_sha256"] for r in previous if r["status"] != "absent"}
route = {str(Path(x.split()[1]).with_suffix("")).replace("/","."):bytes.fromhex(x.split()[0]).hex(":")
         for x in Path("Evidence/RouteInputs.sha256").read_text().splitlines()}
baseline = prior | route
added = {r["to_module"]:r for r in rows("StudySources")}
extra = "CredProofs.Applied.Extension.Opening"
appended = set(added) | {extra}
check(len(added) == 31 and not appended & baseline.keys() and not prior.keys() & route.keys()
      and kept == baseline.keys() | appended, "not the disjoint union")
sources = {m:r["before_sha256"] for m,r in added.items()} | {extra:"-"}
imports = {}
for r in manifest:
    m = r["module"]
    f = source(m)
    code = f.read_bytes()
    check(digest(code) == r["integrated_sha256"], m)
    origin = ("P0+import" if m == "CredProofs" else "P0" if m in prior else "P1" if m in route
              else "Inclusion" if m == extra else "Study" + added[m]["from_module"][1])
    check(r["origin"] == origin, m)
    if m == "CredProofs":
        suffix = (b"import CredProofs.Applied.OverlapReuse\nimport CredProofs.Results.ReplayExtension\n"
                  b"import CredProofs.Results.DateDomain\n")
        check(code.endswith(suffix), "root extension")
        code = code[:-len(suffix)]
    if m in appended:
        check(sources[m] == r["source_sha256"], "study pin " + m)
    else:
        check(digest(code) == r["source_sha256"] == baseline[m], "source pin " + m)
    imports[m] = set()
    for dep in re.findall(r"^import\s+(\S+)", f.read_text(), re.M):
        check(dep in kept or dep.startswith(("Mathlib.", "VCVio.")), dep)
        if dep in kept:
            imports[m].add(dep)
check(closure("CredProofs", imports) == kept, "missing default import")
check(all(closure(m, imports) <= prior.keys() for m in prior if m != "CredProofs"), "back-edge to P1")
check(closure("CredProofs.Applied.OverlapReuse", imports) - prior.keys() == route.keys(), "orphan P1 module")
check(len(closure("CredProofs.Applied.OverlapReuse", imports)) == 144, "standalone import scope")
for group, root in (("P1.", "ReplayExtension"), ("P2.", "DateDomain")):
    wanted = {m for m,x in added.items() if x["from_module"].startswith(group)}
    if group == "P1.":
        wanted.add(extra)
    check(closure("CredProofs.Results." + root, imports) & appended == wanted, root + " study imports")
check(all(v[0] != "CredProofs" for v in decl.values()), "top level must be import-only")
expected = [(n, *decl[n][:4]) for n in sorted(decl)]
check(expected == [(x["name"], x["module"], x["kind"], int(x["start"]), int(x["end"]))
                   for x in rows("ScopeDeclarations")], "declaration inventory")
check(sum(v[1] == "thm" for v in decl.values()) == 3153, "theorem inventory")
for r in rows("ScopeDeclarations"):
    check(digest(" ".join(decl[r["name"]][4]).encode()) == r["typed_edges_sha256"], r["name"])
check([(n,*decl[n][:4]) for n in sorted(decl) if decl[n][0] in prior] ==
      [(x["name"],x["module"],x["kind"],int(x["start"]),int(x["end"]))
       for x in rows("Previous/ScopeDeclarations")], "P0 declarations")
check(len(rows("Previous/ScopeDeclarations")) == 7183, "P0 count")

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
check(len(roots) == 855 and sum(r["kind"] == "thm" for r in roots.values()) == 465, "root counts")
prior_roots = rows("Previous/Roots")
check(len(prior_roots) == 443 and sum(x["kind"] == "thm" for x in prior_roots) == 292 and
      all(roots.get(x["name"]) == x for x in prior_roots), "P0 graph drift")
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
headlines = rows("Previous/Headlines")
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
links = rows("Previous/PaperLinks")
check(Counter(x["scope"] for x in links) == {"retained":288, "audit":15, "separate":110}, "paper links")
for r in links:
    if r["scope"] == "separate":
        check(r["scoped"] == "-" and r["reference"] not in decl, r["original"])
    elif r["scope"] == "audit":
        path, line = r["scoped"].split(":")
        check(Path(path).read_text().splitlines()[int(line)-1].strip(), path)
    else:
        pin(r["reference"], r["scoped"])
print("SCOPE PASS 454 modules, 8007 declarations, 855 graphs including 443 P0, 5 rejected injections, 20 cells, 413 historical links")
