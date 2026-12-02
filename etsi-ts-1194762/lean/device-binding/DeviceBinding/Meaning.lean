-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.Statement
import DeviceBinding.Signature
import Socket.Contract
import Mathlib.Data.ZMod.Basic

/-! # Meaning of a parsed device-key statement (A.7.2.4 and A.7.2.11)

The public inputs represent the parsed device message and ordered BBS commitments.
The encoding, message hash and P-256 coordinate map are fixed by the profile
instance, outside the per-proof statement. A verifier instantiation must derive
the message from the same request, envelope, key commitments and nonce. The
local extractor must return explicit openings or an explicit Tom binding failure.
-/

namespace DeviceBinding

variable {B F G1 P Tom TF : Type}
  [Field B] [Field F] [AddCommGroup P] [Module F P]
  [AddCommGroup Tom] [SMul TF Tom]

/-- Meaning for the socket on parsed public inputs. The issuance predicate is
about the scalar messages alone. The local witness is the ECDSA pair (r,s). -/
def deviceMeaning (canonical : B → Nat) (messageHash : ByteArray → F)
    (coordinates : P → Option (Nat × Nat)) (G : P) (GT HT : Tom) :
    Socket.Meaning B G1 (PublicStatement G1) where
  commits s := s.commitments
  iss s ms := IsDeviceEncoding s.limbBits (ms.map canonical)
  Wit := F × F
  rel s ops sig :=
    let xy := keyXY s.limbBits (ops.map fun op => canonical op.1)
    let xr := fun (R : P) => (((coordinates R).map Prod.fst).getD 0 : F)
    ∃ Q : P, Q ≠ 0 ∧ coordinates Q = some xy ∧
      SignatureValid xr G Q (messageHash s.message) sig.1 sig.2
  Brk := BindingCollision TF
  breaks _ col := col.first ≠ col.second ∧
    col.first.1 • GT + col.first.2 • HT = col.second.1 • GT + col.second.2 • HT

end DeviceBinding
