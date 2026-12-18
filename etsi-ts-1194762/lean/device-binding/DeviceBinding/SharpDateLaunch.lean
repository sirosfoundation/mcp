-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateFixture
import DeviceBinding.SharpDateDriver

/-! A successful BBS call with a nonzero core word. The DATE reply,
nonce-bound digest and range randomness are unrestricted. -/
namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace Fixture
open BbsVectorPrivacy
variable (b : Basis) (digest : BindingDigest) (tape : Tape request)

def bbsInput : (bbs b).Prepared 1 :=
  (single b digest).prepare (witness b) (registered b digest) (admitted b digest)
    (⟨1,one_ne_zero⟩,⟨1,one_ne_zero⟩) (1,2,2,fun _ => 1,fun _ => 1) tape

def psTape : (ps b).Tape :=
  ⟨fun _ => 1,1,1,(fun _ => 1,1,fun _ => 1),tape⟩

def bbsOracle (H : ByteArray → FieldWord) (a : BbsDate.Addresses) : FieldWord :=
  if a.1 = 0 then 1 else H a.2

local notation "A" => bbsInput b digest tape

theorem first_valid (H : ByteArray → FieldWord) :
    (A).Valid (bbsOracle H ∘ (A).queries) := by
  have nz : ((3 : BLSScalar) • b.g) ≠ 0 :=
    smul_ne_zero (by decide : (3 : BLSScalar) ≠ 0) b.nz
  have snz := (admitted b digest).related.signed_nonzero
  have sig := (admitted b digest).related.signature
  change ((1 + 1 : BLSScalar) • ((3 : BLSScalar) • b.g)) = signedPoint (stmt b) (witness b) at sig
  refine ⟨?_,?_,?_,fun _ => point b,?_,?_,?_,?_,?_,?_⟩
  · exact smul_ne_zero (by decide : (1 : BLSScalar) * 1 ≠ 0) nz
  · change (1 : BLSScalar) • ((1 : BLSScalar) • signedPoint (stmt b) (witness b)) -
        (1 : BLSScalar) • (((1 : BLSScalar) * 1) • ((3 : BLSScalar) • b.g)) ≠ 0
    rw [← sig,add_smul,one_mul]
    simpa only [one_smul,add_sub_cancel_right] using nz
  · exact smul_ne_zero (one_ne_zero : (1 : BLSScalar) ≠ 0) snz
  · exact (by decide : scalarAnswer 1 ≠ 0)
  · exact (by decide : (1 : BLSScalar) + 1 * scalarAnswer 1 ≠ 0)
  · exact (by decide : (2 : BLSScalar) + -(1 * scalarAnswer 1) ≠ 0)
  · exact (by rw [inv_one]; decide : (2 : BLSScalar) + -((1 : BLSScalar)⁻¹ * scalarAnswer 1) ≠ 0)
  · exact fun _ => (by decide : (1 : BLSScalar) + 1 * scalarAnswer 1 ≠ 0)
  · exact fun _ => (by decide : (1 : BLSScalar) + 1 * scalarAnswer 1 ≠ 0)

def bbsOutput (H : ByteArray → FieldWord) :=
  let v := bbsOracle H ∘ (A).queries
  ((A).reply v,v)

theorem bbs_success (H : ByteArray → FieldWord) :
    (A).wallet (bbsOracle H) = some (bbsOutput b digest tape H) := by
  simp only [BbsDate.Config.Prepared.wallet,ite_eq_left (first_valid b digest tape H)]
  rfl

end Fixture
end DeviceBinding.SharpDate
