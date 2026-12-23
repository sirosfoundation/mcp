"""Verify the frozen statement closure against source and kernel expressions."""
from hashlib import sha256
from pathlib import Path
import difflib
import re
import subprocess
import sys

PIN = "5cf1a52495eb1863f0ab5c3a4d01348f47fbe96c"
PAPER = "20a2cb00a1f53414e1f76ae8663ceab6cef3c1fd"
MANIFEST = Path("Evidence/Statements.sha256")
DIGEST = "ab6f7ec29a6c74402a0f79d8985c65bfd14a40aad278a8a201b61acaef713c51"

def require(ok, message):
    if not ok:
        raise SystemExit("FREEZE FAIL " + message)

def compute(lines):
    modules = set()
    declarations = {}
    for raw in lines:
        fields = raw.removesuffix(b"\n").split(b"\t")
        if len(fields) == 2 and fields[0] == b"MODULE":
            mod = fields[1].decode()
            require(re.fullmatch(r"CredProofs(?:\.[A-Za-z0-9_]+)+", mod) and
                    mod not in modules, "invalid or repeated module " + mod)
            modules.add(mod)
            continue
        require(len(fields) == 5 and fields[0] == b"DECL",
                "unexpected inventory output " + repr(raw[:180]))
        _, mod, name, ty, val = fields
        mod, name = mod.decode(), name.decode()
        require(mod in modules and name and name not in declarations and ty and val,
                "invalid or repeated declaration " + name)
        declarations[name] = (mod, sha256(ty).hexdigest(), sha256(val).hexdigest())
    require(len(modules) == 82 and "CredProofs.Statements" in modules,
            f"unexpected statement closure of {len(modules)} modules")
    require(len(declarations) == 2631, f"unexpected {len(declarations)} constants")
    out = ["# CredProofs.Statements v1", "# base " + PIN, "# paper " + PAPER,
           "# file<TAB>path<TAB>SHA-256",
           "# decl<TAB>module<TAB>name<TAB>type SHA-256<TAB>value or rules SHA-256"]
    paths = [m.replace(".", "/") + ".lean" for m in sorted(modules)]
    for p in paths + ["lake-manifest.json", "lakefile.toml", "lean-toolchain"]:
        out.append("\t".join(["file", p, sha256(Path(p).read_bytes()).hexdigest()]))
    for n, (m, ty, val) in sorted(declarations.items()):
        out.append("\t".join(["decl", m, n, ty, val]))
    return ("\n".join(out) + "\n").encode()

def compare(want, got):
    if want == got:
        return
    diff = difflib.unified_diff(want.decode().splitlines(), got.decode().splitlines(),
                                "frozen", "current", lineterm="", n=0)
    for line in diff:
        print(line, file=sys.stderr)
    raise SystemExit("FREEZE FAIL changed inputs require a reviewed change request")

def check():
    want = MANIFEST.read_bytes()
    require(sha256(want).hexdigest() == DIGEST, "manifest hash changed")
    result = subprocess.run(["lean", "-j4", "-DwarningAsError=true", "Audit/Freeze.lean"],
                            stdout=subprocess.PIPE, check=True)
    got = compute(result.stdout.split(b"\n")[:-1]) if result.stdout.endswith(b"\n") else None
    require(got is not None, "truncated inventory")
    compare(want, got)
    print(f"FREEZE PASS {PIN} 82 sources, 3 configuration files, 2631 type and body pairs")

if __name__ == "__main__":
    require(len(sys.argv) == 1, "verification takes no arguments")
    check()
