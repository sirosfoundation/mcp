"""Verify the frozen statement closure against source and kernel expressions."""
from hashlib import sha256
from pathlib import Path
import difflib
import re
import subprocess
import sys

PIN = "55036246e6fb46c6ceae88dbda29eef7e2fa4b1f"
PAPER = "7389141eefb5542734408deb66890bb81534f6a2"
MANIFEST = Path("Evidence/Statements-CR9-release.sha256")
LEGACY_DIGEST = "24a28c1be2c8876beb72638fbaee0d5bf8e2682ad9795a2bf60fd45c8379cce7"
CR8_DIGEST = "b734e58faaca318ecf4070d6d65ab1bfd692ca84520f59d6b0b9377c16f4b60b"

PREPROOF_DIGEST = "c840ffc53480e015268e93cb9822bbf28236a42cdc160a9ab95eac67684bdaab"

DIGEST = "b8396fb85e808328b04ad7975d68ca942c568345eb4fe6dcb5744ea6f2a42988"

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
    require(len(modules) == 87 and "CredProofs.Statements" in modules,
            f"unexpected statement closure of {len(modules)} modules")
    require(len(declarations) == 2646, f"unexpected {len(declarations)} constants")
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
    require(sha256(Path("Evidence/Statements.sha256").read_bytes()).hexdigest() == LEGACY_DIGEST,
            "previous statement record changed")
    require(sha256(Path("Evidence/Statements-CR8.sha256").read_bytes()).hexdigest() == CR8_DIGEST,
            "CR-8 statement record changed")
    want = MANIFEST.read_bytes()
    require(sha256(want).hexdigest() == DIGEST, "manifest hash changed")
    initial = Path("Evidence/Statements-CR9.sha256").read_bytes()
    require(sha256(initial).hexdigest() == PREPROOF_DIGEST, "pre-proof manifest changed")
    prior = Path("Evidence/Statements-CR8.sha256").read_bytes()
    def pairs(data):
        return {r for r in data.splitlines() if r.startswith(b"decl\t")}
    require(len(pairs(prior)) == 2630 and pairs(prior) < pairs(initial),
            "earlier kernel pair changed")
    require(len(pairs(initial)) == 2646 and pairs(initial) == pairs(want),
            "annotation changed a kernel pair")
    a,b = initial.splitlines(),want.splitlines()
    require(len(a) == len(b) and [x.split(b"\t")[1] for x,y in zip(a,b) if x != y] ==
            [b"CredProofs/Model/Examples.lean",b"CredProofs/Paper/Generic/Limits.lean"],
            "unexpected annotation delta")
    result = subprocess.run(["lean", "-j4", "-DwarningAsError=true", "Audit/Freeze.lean"],
                            stdout=subprocess.PIPE, check=True)
    got = compute(result.stdout.split(b"\n")[:-1]) if result.stdout.endswith(b"\n") else None
    require(got is not None, "truncated inventory")
    compare(want, got)
    print(f"FREEZE PASS {PIN} 87 sources, 3 configuration files, 2646 type and body pairs")

if __name__ == "__main__":
    require(len(sys.argv) == 1, "verification takes no arguments")
    check()
