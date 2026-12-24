"""Fail on identifying text in the source distribution, including paths."""
from hashlib import sha256
from pathlib import Path
import os
import re

# Keep the detector itself admissible in anonymous source distributions.
machine = b"99" + b"50"
markers = [b"si" + b"ros", b"alt" + b"mann", b"pet" + b"er", machine,
           b"192" + b".168.", b"/Us" + b"ers/"]
manifests = {Path("Evidence/Statements.sha256"): b"LEGACY_DIGEST",
             Path("Evidence/Statements-CR8.sha256"): b"CR8_DIGEST",
             Path("Evidence/Statements-CR9.sha256"): b"PREPROOF_DIGEST",
             Path("Evidence/Statements-CR9-release.sha256"): b"DIGEST"}
def contains(data):
    return any(s.lower() in data.lower() for s in markers)

def text(path, data):
    if path not in manifests:
        return data
    # Only the verified digest columns can coincidentally contain the machine digits.
    expected = re.search(rb'^' + manifests[path] + rb' = "([0-9a-f]{64})"$',
                         Path("Audit/freeze.py").read_bytes(), re.M)
    if not expected or sha256(data).hexdigest().encode() != expected[1]:
        raise SystemExit("IDENTITY FAIL unverified manifest")
    out = []
    for line in data.splitlines(keepends=True):
        if line.startswith((b"file\t", b"decl\t")):
            n = 2 if line.startswith(b"decl\t") else 1
            prefix, *hashes = line.removesuffix(b"\n").rsplit(b"\t", n)
            if len(hashes) != n or not all(re.fullmatch(rb"[0-9a-f]{64}", s) for s in hashes):
                raise SystemExit("IDENTITY FAIL malformed digest column")
            line = prefix + b"\t" + b"\t".join(h.replace(machine, b"0000") for h in hashes) + b"\n"
        out.append(line)
    return b"".join(out)

def check():
    for s in markers:
        for test in (s, s.upper(), s.lower()):
            if not contains(b"src/" + test + b"-check") or not contains(text(Path("report"), test)):
                raise SystemExit("IDENTITY FAIL detector")
    if not contains(text(Path("report"), (b"a"*30) + machine + b"b"*30)):
        raise SystemExit("IDENTITY FAIL digest outside manifest")
    count = 0
    def fail(_):
        raise SystemExit("IDENTITY FAIL unreadable path")
    for root, dirs, files in os.walk(".", onerror=fail):
        if root == ".":
            dirs[:] = [n for n in dirs if n not in (".git", ".lake")]
            files = [n for n in files if n != ".git"]
        for n in dirs + files:
            path = Path(root) / n
            if contains(os.fsencode(path)) or path.is_symlink():
                raise SystemExit("IDENTITY FAIL path or link")
        for n in files:
            path = Path(root) / n
            if not path.is_file() or contains(text(path, path.read_bytes())):
                raise SystemExit(f"IDENTITY FAIL {path}")
            count += 1
    print(f"IDENTITY PASS {count} source and evidence files")

if __name__ == "__main__":
    check()
