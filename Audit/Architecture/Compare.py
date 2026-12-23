"""Cross-check the architecture without changing the registered audit."""
import csv
from pathlib import Path
import sys


def lines(path):
    return Path(path).read_text(encoding="utf-8").splitlines()


def records(path):
    return list(csv.DictReader(lines(path), delimiter="\t"))


def require(condition, detail):
    if not condition:
        raise SystemExit(detail)


evidence = Path("Evidence/Architecture")
inventory, exact = sys.argv[1:]
actual = sorted(s[4:] for s in lines(inventory) if s.startswith("ROW\t"))
expected = sorted(lines(evidence / "Additions.tsv")[1:])
require(len(expected) > 0 and expected == actual, "Added names, modules, kinds or axioms differ")
require(len(actual) == len({row.split("\t")[0] for row in actual}), "Duplicate name")
checks = {line.split()[1] for line in lines(exact) if line.startswith("PASS ")}
require(len(checks) == 10, "Incomplete type or dependency checks")
routes = {
    "compose": "Spec.Composition",
    "add": "Spec.AddPredicate",
    "replaceCore": "Spec.ReplaceCore",
    "replacePredicate": "Spec.ReplacePredicate",
    "remove": "Spec.RemovePredicate",
}
cells = {(k, v) for k in routes for v in ("completeness", "knowledge", "issuance", "privacy")}
baseline = records("Evidence/Matrix.tsv")
index = records(evidence / "Operations.tsv")
require(len(baseline) == len(index) == len(cells), "Incomplete matrix")
for old, new in zip(baseline, index):
    k = (old["change"], old["property"])
    require(k in cells, f"Extra or duplicated cell {k}")
    cells.remove(k)
    require(old["theorem"] + "FromSpec" in checks, f"No type comparison for {k}")
    require(new["specification"] == routes[k[0]], f"Wrong operation for {k}")
    for a, b in [("change","operation"), ("id","claim"), ("property","property"),
                 ("route","route"), ("allowance","allowance"), ("conditions","obligations")]:
        require(old[a] == new[b], f"Changed {a} for {k}")
require(not cells, "Missing cell")
print(f"PASS {len(actual)} additions, {len(checks)} exact endpoints, {len(index)} matrix cells")
