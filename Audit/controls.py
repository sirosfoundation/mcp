"""Mutate copies of S and Q reports only. Reject unexpected failure reasons."""
import subprocess
import sys
import tempfile
from pathlib import Path

directory = Path(sys.argv[1] if len(sys.argv) > 1 else ".lake/review")
base = directory / "Addition.tsv"
cases = (
    ("S9", "Theory.Append.Knowledge.appendOpenedKnowledge", "+vModel.Installation.coreTrial", "excluded reference"),
    ("S11", "Theory.Append.Logged.appendIssuedRecovery", "+vModel.Early.forge", "excluded reference"),
    ("S12", "Theory.Append.Separation.appendSeparation", "+vTheory.Append.Suite.appendSuitePresentation", "excluded reference"),
    ("Q2", "Theory.Review.membersCompleteOnRequests", "-tModel.Family.WellFormed", "WellFormed"),
    ("Q5", "Theory.Review.directOnRequests", "+vModel.Installation.coreComplete", "excluded"),
    ("Q6", "Theory.Review.reliableOnRequests", "-vTheory.Append.Honest.appendHonestCorrespondence", "appendHonestCorrespondence"),
)
for code, root, delta, reason in cases:
    parent = code.startswith("S")
    source = base if parent else directory / "request.tsv"
    rows = [s.split("\t") for s in source.read_text().splitlines()]
    targets = [r for r in rows if r[0] == "DECL" and r[3] == "CredProofs." + root]
    if len(targets) != 1:
        raise ValueError(root)
    target = targets[0]
    edge = delta[1] + "CredProofs." + delta[2:]
    if delta.startswith("-"):
        target.remove(edge)
    else:
        if edge in target:
            raise ValueError(edge)
        target.append(edge)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "mutation.tsv"
        path.write_text("".join("\t".join(r) + "\n" for r in rows))
        args = ["Audit/addition.py"] if parent else ["Audit/request_graph.py", str(base)]
        run = subprocess.run([sys.executable, *args, str(path)], text=True, capture_output=True)
        detail = run.stderr + run.stdout
        if run.returncode == 0 or code not in detail or reason not in detail:
            raise ValueError((code, detail[-400:]))
        print("REJECTED", code, delta)
