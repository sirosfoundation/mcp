#!/usr/bin/env python3
# Copyright (c) 2026 The SIROS Foundation
# SPDX-License-Identifier: Apache-2.0
"""Compare the registered framing and ordinary field readers on shared data.

After building device-binding, run from that package with
lake env python3 scripts/ComparePublicFields.py /path/to/certified/acl2
The directory should contain package.lsp and a7/. Set ACL2 for the executable.
The proof strings are opaque framing inputs, not cryptographic test vectors.
"""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

package = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("certified", type=Path)
tree = parser.parse_args().certified.resolve()
source = package.parents[1] / "acl2"
for path in source.rglob("*"):
    if path.suffix in {".lisp", ".acl2", ".lsp"}:
        copy = tree / path.relative_to(source)
        if path.read_bytes() != copy.read_bytes():
            raise SystemExit(f"Certified source mismatch at {copy}")

# Include a 256-byte word, high bits and a leading zero.
bps = [list(range(256)), [0, 9], [255, 0, 127], [1, 2, 0, 3]]
nonce = list(range(32))
target = [0, 255, 42]
ids = [b"date-range/1", b"pseudonym/1", b"ecdsa-pop/1"]
sha = [11] * 32
shake = [13] * 16


def acl(v):
    return "'(" + " ".join(map(str, v)) + ")"


def lean(v):
    return "[" + ",".join(map(str, v)) + "]"


def run(command, cwd, stdin, env):
    r = subprocess.run(command, cwd=cwd, input=stdin, env=env, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    m = re.search(r"(?m)^BRIDGE-BEGIN\s*\n(.*?)\nBRIDGE-END\s*$", r.stdout, re.S | re.M)
    if r.returncode or not m or re.search(
            r"ACL2 Error|Warning \[(Uncertified|Skip-proofs|Defaxioms)\]|TTAG NOTE", r.stdout):
        raise SystemExit(r.stdout[-5000:])
    data = m.group(1).strip()
    if not re.fullmatch(r"[\d()\[\],\s]+", data):
        raise SystemExit(f"Non-numeric reply {data}")
    return list(map(int, re.findall(r"\d+", data)))


# The miss, duplicate and shadow entries must be evaluated using actual lookup.
lisp = f"""
(set-ld-error-action '(:exit 1) state)
(ld "package.lsp")
(in-package "ETSI-CD")
(include-book "a7/socket/four-flat-payload")
(include-book "a7/device-binding/socket-public-constructor")
(let* ((bytes (four-wallet-wire {' '.join(map(acl, bps))}))
       (sha (ep-retain-read-cells '((5) (9) (5))
              (list (cons '(5) {acl(sha)}) (cons '(5) '(99)))))
       (shake (ep-retain-read-cells '((5)) (list (cons '(5) {acl(shake)}))))
       (record (ep-ordinary-rows {acl(target)} bytes {acl(nonce)} '(42) 0 2
                 nil nil '(3) nil nil sha shake))
       (tgt (car (ep-accepted-fields-result record))))
  (cw "~%BRIDGE-BEGIN~%~x0~%BRIDGE-END~%"
      (append (a7-encode-schema *four-schema*)
              (ep-accepted-field :presentation record)
              (ep-accepted-field :nonce record) tgt
              (list (len sha) (len shake)
                    (if (ep-read-cell '(9) sha) 1 0)
                    (if (equal (cdr (ep-read-cell '(5) sha)) '(99)) 1 0)
                    (if (equal tgt '(0 255 43)) 1 0)
                    (if (equal (ep-accepted-field :nonce record) '(0)) 1 0)
                    (if (consp (ep-accepted-fields-result (ep-common-fields :invalid))) 1 0))
              (cdr (ep-read-cell '(5) sha)) (cdr (ep-read-cell '(5) shake)))))
(acl2::good-bye)
"""
env = dict(os.environ, ACL2_CUSTOMIZATION="NONE", ACL2_BOOK_HASH_ALISTP="NIL")
if (tree.parent / "acl2-projects").exists():
    env["ACL2_PROJECTS"] = str(tree.parent / "acl2-projects")
ac = run([os.environ.get("ACL2", str(Path.home() / "acl2/saved_acl2"))], tree, lisp, env)

program = f"""
import PublicFieldConstructor
import FourWalletPublicWire
open DeviceBinding.AcceptedTranscript DeviceBinding.SharedShaReplay.AuxiliaryCommon
open DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.RegisteredCurves.CommonEvidence
open PublicFields
def main : IO Unit := do
  let payload := frameAnnexPresentation (FourWallet.Bridge.parts {' '.join(map(lean, bps))})
  let s := Staged.retainCells [([5],{lean(sha)}),([5],[99])] [[5],[9],[5]]
  let x := Staged.retainCells [([5],{lean(shake)})] [[5]]
  let nonce : Octets := {lean(nonce)}
  let create := emit (bytes payload) (bytes nonce) [42] 0 2 ⟨s,x⟩
  let r := create (some ⟨bytes {lean(target)}, .nil, .nil, [3], .nil, .nil⟩)
  let some t := r.readOriginalTarget | throw (IO.userError "target")
  let some w := (get r ":presentation").readOctets | throw (IO.userError "wire")
  let some n := (get r ":nonce").readOctets | throw (IO.userError "nonce")
  let some a := readCells (get r ":sha-cells") | throw (IO.userError "sha")
  let some b := readCells (get r ":shake-cells") | throw (IO.userError "shake")
  let invalid := Staged.commonFields Staged.pickBbs (create none)
  let checks : List Nat := [a.length, b.length, (a.lookup [9]).isSome.toNat,
    (a.lookup [5] == some [99]).toNat, (octets t == [0,255,43]).toNat,
    (n == [0]).toNat, invalid.readOriginalTarget.isSome.toNat]
  let result := (FourWallet.encodedSchema ++ w ++ n ++ octets t).map UInt8.toNat ++
    checks ++ (((a.lookup [5]).getD [] ++ (b.lookup [5]).getD []).map UInt8.toNat)
  IO.println "BRIDGE-BEGIN"
  IO.println (toString result)
  IO.println "BRIDGE-END"
"""
with tempfile.TemporaryDirectory() as tmp:
    script = Path(tmp) / "Compare.lean"
    script.write_text(program)
    ln = run(["lean", "-DwarningAsError=true", "--run", str(script)], package, "", os.environ.copy())

if ac != ln:
    ix = next((i for i, (x, y) in enumerate(zip(ac, ln)) if x != y), min(len(ac), len(ln)))
    raise SystemExit(f"First mismatch at {ix}, ACL2 {ac[ix:ix+8]}, Lean {ln[ix:ix+8]}")


def frame(v, w):
    return len(v).to_bytes(w, "big") + bytes(v)


expected = b"BCDP\x01\x01\x00\x00" + frame(bps[0], 4) + b"\x03" + b"".join(
    frame(i, 1) + frame(v, 4) for i, v in zip(ids, bps[1:]))
if ac[123:] != list(expected) + nonce + target + [2, 1, 0, 0, 0, 0, 0] + sha + shake:
    raise SystemExit("Unexpected payload, extracted bytes, cache or negative control")
print(f"PASS ACL2/Lean {len(ac)} bytes, schema 123, frame {len(expected)}, "
      f"nonce 32, target 3, 7 controls, SHA 32, SHAKE 16. SHA256 {hashlib.sha256(bytes(ac)).hexdigest()}")
