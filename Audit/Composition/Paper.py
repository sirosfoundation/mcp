# SPDX-License-Identifier: Apache-2.0
"""Optional read-only comparison with the referenced draft, without checkout."""
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

REVISION = "3951da401b877e8fd95005a17729a37723a71acd"
SNAPSHOT = "40fe5d30f05f304a9a5926b826bfc3337ccf9577"
LINKS = {
    "coreproof": "Lib/Socket/Credential", "appproof": "Lib/DeviceBinding",
    "attrproof": "Attribution", "auditproof": "Audit", "holderproof": "Holders",
    "verifyproof": "Verify", "proofsource": "Lib",
}
SECTIONS = {
    "abstract": "Abstract", "introduction": "I", "preliminaries": "II",
    "contracts-opening": "III", "contracts-core": "III",
    "contracts-predicates": "III", "contracts": "III",
    "secure-composition": "IV", "shared-oracle": "V", "replacement": "VI",
    "applications": "VII", "mechanization": "VIII", "related-work": "IX", "conclusion": "X",
    "annexes/composition": "A", "annexes/cores": "B", "annexes/recovery": "C",
    "annexes/privacy": "D", "annexes/evidence": "E",
}
ref = re.compile(r"\\("+"|".join(LINKS)+r")\s*\{([^}]+)\}\s*\{([0-9]+)\}")


def get(path):
    return subprocess.check_output(
        ["git", "-C", sys.argv[1], "show", REVISION + ":" + path], text=True)


def active(text):
    return "\n".join(re.split(r"(?<!\\)%", line, 1)[0] for line in text.splitlines())


def extract():
    root = active(get("main.tex"))
    if r"\newcommand{\proofpin}{" + SNAPSHOT + "}" not in root:
        raise ValueError("Unexpected proof snapshot")
    included = set()

    def visit(text):
        for k in re.findall(r"\\(?:input|include)\{([^}]+)\}", text):
            name = k.removesuffix(".tex")
            if name in included:
                raise ValueError(f"Duplicate include {name}")
            included.add(name)
            lines = active(get(name + ".tex"))
            yield name, lines
            yield from visit(lines)

    yield "section\ttex\ttex_line\tmacro\tfile\tline\tline_sha256"
    for name, text in visit(root.split(r"\begin{document}")[-1]):
        found = list(ref.finditer(text))
        if len(found) != len(re.findall(r"\\(?:" + "|".join(LINKS) + r")\b", text)):
            raise ValueError(f"Check nonliteral reference in {name}")
        for m in found:
            source = Path(LINKS[m[1]], m[2] + ".lean")
            line = int(m[3])
            if line < 1:
                raise ValueError("Invalid source line")
            position = text.count("\n", 0, m.start()) + 1
            raw = source.read_text().splitlines()[line - 1]
            yield "\t".join((SECTIONS[name], name + ".tex", str(position), m[1],
                             source.as_posix(), str(line), sha256(raw.encode()).hexdigest()))


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 Audit/Composition/Paper.py PATH_TO_LOCAL_PAPER_GIT")
    index = list(extract())
    if ("\n".join(index) + "\n").encode() != Path("Evidence/Composition/Links.tsv").read_bytes():
        sys.exit("Unexpected differences in the draft reference index")
    print(f"PASS all {len(index)-1} literal references at {REVISION}")
