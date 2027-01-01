"""Verify the frozen baseline views and reverse the 31 study source relocations."""
import csv
from hashlib import sha256
from pathlib import Path
import re


def check(ok, label):
    if not ok:
        raise ValueError(label)


def digest(data):
    return sha256(data).digest().hex(":")


def source(m):
    return Path(m.replace(".", "/") + ".lean")


def check_input(path, expected, rewrite):
    head, *lines = path.read_text().splitlines()
    out = [head]
    for line in lines:
        r = rewrite(line.split("\t"))
        if r:
            out.append("\t".join(r))
    check(digest(("\n".join(out) + "\n").encode()) == expected, str(path))


def baseline_module(r):
    if r[0] == "CredProofs":
        content = Path("CredProofs.lean").read_bytes()
        suffix = b"import CredProofs.Results.ReplayExtension\nimport CredProofs.Results.DateDomain\n"
        check(content.endswith(suffix), "integration imports")
        r[-1] = digest(content[:-len(suffix)])
    return r if r[0] not in added else None


def baseline_axioms(r):
    # A generated equation is also emitted by Agreement in the enlarged library.
    if r[2] == "CredProofs.Model.Installation.coreInput.eq_1":
        check(r[:2] == ["library","thm"] and r[3] == "-", "common equation")
        return None
    return r if r[2] not in new_names else None


e = Path("Evidence")
profile = e/"StudySources.tsv"
check(digest(profile.read_bytes()) ==
      "3d:cf:90:95:92:55:fb:78:f4:74:f8:74:8f:ea:2b:b3:64:d6:ce:3e:65:ce:84:2b:cd:41:ca:d3:3a:04:61:d2",
      "study inputs")
rows = list(csv.DictReader(profile.open(), delimiter="\t"))
mapping = {r["to_module"]:r["from_module"] for r in rows}
added = set(mapping) | {"CredProofs.Applied.Extension.Opening"}
new_names = {r["name"] for r in csv.DictReader(open(e/"ScopeDeclarations.tsv"), delimiter="\t")
             if r["module"] in added}
check(len(new_names) == 622, "inventory size")
for row in rows:
    m = row["to_module"]
    data = source(m).read_bytes()
    check(digest(data) == row["after_sha256"], m)
    text = data.decode()
    if m == "CredProofs.Lemmas.DateDomain":
        text = text.replace("import CredProofs.Lemmas.Primality\n", "import Mathlib.Algebra.Field.ZMod\n")
    if m == "CredProofs.Results.ReplayExtension":
        text = text.replace("import CredProofs.Applied.Extension.Opening\n",
                            "import CredProofs.Applied.Extension.TwoDates\n")
    for new, old in mapping.items():
        text = text.replace("import " + new + "\n", "import " + old + "\n")
    lines = text.splitlines(keepends=True)
    if row["renamed_lines"] != "-":
        for i in map(int, row["renamed_lines"].split(",")):
            lines[i-1], changed = re.subn(r"\badmitted\b", "admit", lines[i-1])
            check(changed == 1, (m,i))
    check(digest("".join(lines).encode()) == row["before_sha256"], "reconstructed " + m)
check_input(e/"Modules.tsv",
            "a9:90:8e:cc:d7:76:29:bb:58:15:13:ad:b8:c5:82:47:a4:d0:a9:9c:7f:51:5a:3e:20:52:4a:0e:1f:ab:6c:b5",
            baseline_module)
check_input(e/"ScopeDeclarations.tsv",
            "df:6b:85:63:ce:0d:96:ff:6d:85:90:2e:44:f2:99:3c:35:2f:cb:6c:ee:57:e1:2c:a3:6f:12:2e:bc:cd:e0:b5",
            lambda r: None if r[1] in added else r)
check_input(e/"Roots.tsv",
            "e3:1d:27:5f:61:39:c5:b4:d7:5e:0d:ca:b3:87:37:8e:77:b0:f9:3c:12:9d:09:4b:c5:82:95:75:de:c2:84:71",
            lambda r: None if r[0] in new_names else r)
# Reconstruct the prior sorted table, including the equation's original owner.
head, *facts = (e/"AxiomSets.tsv").read_text().splitlines()
prior = ["\t".join(r) for line in facts if (r := baseline_axioms(line.split("\t")))]
prior.append("audit\tthm\tCredProofs.Model.Installation.coreInput.eq_1\t-")
check(digest(("\n".join([head]+sorted(prior))+"\n").encode()) ==
      "40:dd:63:ce:31:3f:de:a7:0a:bc:9b:59:50:88:f4:42:91:f8:91:e9:7b:f8:aa:8d:f1:ad:5d:c1:54:be:55:2e",
      "prior axioms")
print("PRESERVATION PASS baseline modules, 7385 declarations, 486 closures, axiom sets, 31 study sources")
