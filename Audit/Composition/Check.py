# SPDX-License-Identifier: Apache-2.0
"""Validate fresh observations against the reviewed, path-independent tables."""
from collections import defaultdict
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


HERE = Path("Evidence/Composition")
ARCH = Path("Evidence/Architecture")
TOOL = Path("lean-toolchain").read_text().strip()
PACKAGES = json.loads(Path("lake-manifest.json").read_text())["packages"]
REVS = {p["name"]: p["rev"] for p in PACKAGES if p["type"] == "git"}


def require(test, explanation):
    if not test:
        raise ValueError(explanation)


def table(header, rows):
    return header + "\n" + "".join("\t".join(map(str, row)) + "\n" for row in rows)


def tsv(path):
    with path.open(encoding="utf-8") as file:
        yield from csv.DictReader(file, delimiter="\t")


def records(log, tag):
    for line in log.read_text().splitlines():
        if line.startswith(tag + "\t"):
            yield line.split("\t")[1:]


def check_packages():
    require(len(REVS) == len(PACKAGES), "Expected distinct pinned git libraries")
    for package, revision in REVS.items():
        path = Path(".lake/packages", package)
        head = subprocess.check_output(
            ["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
        require(head == revision, f"{package} has revision {head}, expected {revision}")
        subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD", "--"], check=True)
    spec = subprocess.check_output(["lean", "--version"], text=True)
    version = TOOL.split(":")[1].removeprefix("v")
    require("version " + version + "," in spec, "Toolchain version mismatch")
    return Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())


def imports(logs, repo, prefix):
    """Check every object's owner, every edge and both complete project subtrees."""
    registry = set((ARCH / "Modules.txt").read_text().splitlines())
    project = repo / ".lake/build/lib/lean"
    source = {project: ("project", "-"), prefix / "lib/lean": ("Lean", TOOL)}
    for package, rev in REVS.items():
        source[repo / ".lake/packages" / package / ".lake/build/lib/lean"] = (package, rev)
    observed = {}
    membership = defaultdict(list)
    for root in ("Spec", "Proofs"):
        allowed = {"Spec"} if root == "Spec" else {"Spec", "Proofs"}
        expected = {m for m in registry if m.split(".")[0] in allowed}
        local = set()
        modules = set()
        edges = set()
        for which, name, file, direct in records(logs / (root + ".log"), "MOD"):
            require(which == root and name not in modules, f"Unexpected {root} entry {name}")
            modules.add(name)
            obj = Path(file).resolve()
            rel = Path(name.replace(".", "/") + ".olean")
            base = obj.parents[len(rel.parts) - 1]
            require(base in source and obj == base / rel, f"Unknown {name} provider in {root}")
            require((base == project) == (name in registry), f"Shadowed module {name}")
            if base == project:
                local.add(name)
            edges.update(filter(None, direct.split("|")))
            record = (*source[base], direct)
            require(observed.setdefault(name, record) == record, f"Conflicting facts for {name}")
            membership[name].append(root)
        require(edges <= modules, f"Unresolved imports {edges - modules}")
        require(local == expected, f"Unexpected first-party closure in {root}: {local ^ expected}")
        print(f"PASS {root} imports, {len(local)} local, {len(modules) - len(local)} external")
    return table("module\tprovider\trevision\troots\tdirect_imports",
                 ((name, owner, rev, "|".join(membership[name]), direct)
                  for name, (owner, rev, direct) in sorted(observed.items())))


GENERIC = {
    # Column order follows the property names below.
    "compose": ("Composition.complete", "Composition.knowledge",
                "Composition.issuance", "Composition.privacy"),
    "add": ("Observation.conditional", "recoverAt", "fromPrefix", "Observation.rebuild"),
    "replaceCore": ("Observation.retained", "recoverAt", "fromPrefix", "Observation.shift"),
    "replacePredicate": ("Observation.conditional", "recoverAt", "fromPrefix", "Observation.rebuild"),
    "remove": ("Observation.project", "forgetKnowledge", "fromPrefix", "Observation.project"),
}
PROPERTIES = ("completeness", "knowledge", "issuance", "privacy")


def routes(logs):
    log = logs / "routes.log"
    checks = sorted(records(log, "ROUTE"))
    deps = sorted(records(log, "DEP"))
    targets = {entry[1]: entry[0] for entry in checks}
    require(len(targets) == len(checks) == 8, "Expected eight different endpoint comparisons")
    paths = {(root, name) for root, name, _, body, _ in deps if body == "true"}
    cells = []
    seen = set()
    for entry in tsv(Path("Evidence/Matrix.tsv")):
        change, prop = entry["change"], entry["property"]
        prev = entry["theorem"]
        new = targets[prev]
        rule = "Proofs." + GENERIC[change][PROPERTIES.index(prop)]
        require((new, rule) in paths, f"Missing proof path from {new} to {rule}")
        require((change, prop) not in seen, f"Duplicate cell {change} {prop}")
        seen.add((change, prop))
        cells.append((change, prop, entry["route"], entry["id"], prev, new, rule))
    require(len(cells) == 20, "Incomplete matrix")
    print(f"PASS eight routes, {len(deps)} first-party theorem dependencies, {len(cells)} cells")
    return {
        "Routes.tsv": table("endpoint\tprior\tdirect_step\trequired_paths\texclusions", checks),
        "Dependencies.tsv": table("endpoint\ttheorem\tmodule\tbody_path\talso_in_prior", deps),
        "Matrix.tsv": table("change\tproperty\troute\tid\tprior\tendpoint\tgeneric_step", cells),
    }

DECL = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|public|local)\s+|@\[[^]]*\]\s*)*"
    r"(?:theorem|lemma|def|abbrev|structure|class|instance|inductive|example|alias|opaque)"
    r"\s+([^\s(:{\[]+)")


def locations(logs):
    ranges = defaultdict(set)
    for module, loc, name, lo, hi in records(logs / "cites.log", "SOURCE"):
        require(int(lo) <= int(loc) <= int(hi), "Outside declaration range")
        ranges[module, loc].add((name, lo, hi))
    names = {}
    count = 0
    scripts = 0
    for entry in tsv(HERE / "Links.tsv"):
        file, line = entry["file"], entry["line"]
        require(file.endswith(".lean") and int(line) > 0, "Invalid source reference")
        raw = Path(file).read_text().splitlines()[int(line) - 1]
        digest = hashlib.sha256(raw.encode()).hexdigest()
        require(digest == entry["line_sha256"], f"Cited line changed at {file}:{line}")
        count += 1
        if file.startswith("Audit/"):
            scripts += 1
            names[file, int(line)] = ("script", "-", "-", "-")
            continue
        mod = file.removeprefix("Lib/").removesuffix(".lean").replace("/", ".")
        matches = ranges[mod, line]
        decl = DECL.match(raw)
        if decl:
            matches = {r for r in matches if r[0] == decl[1] or r[0].endswith("." + decl[1])}
        require(len(matches) == 1, f"Ambiguous source {file}:{line} {matches}")
        name, start, end = next(iter(matches))
        category = "declaration" if start == line else "inside"
        names[file, int(line)] = (category, name, start, end)
    print(f"PASS {count} source references, {scripts} script references, {len(names)} locations")
    return table("file\tline\tkind\tdeclaration\tstart\tend",
                 ((*key, *row) for key, row in sorted(names.items())))


def observations(logs, repo, prefix):
    return {"Imports.tsv": imports(logs, repo, prefix),
            "Citations.tsv": locations(logs), **routes(logs)}


if __name__ == "__main__":
    found = observations(Path(sys.argv[1]), Path.cwd().resolve(), check_packages().resolve())
    for name, actual in found.items():
        path = HERE / name
        require(actual.encode() == path.read_bytes(), f"Review differences in {path}")
    print("PASS all composition evidence tables")
