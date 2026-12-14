-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalEnrollment
import DeviceBinding.FourWalletAdmission

/-! # A six-message credential with the registered P-256 coordinates -/

namespace DeviceBinding.AcceptedTranscript.FourWallet

open Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable (d : {s : P256Scalar // s ≠ 0})

/-- The date and sole pseudonym coefficient precede the four 128-bit
device limbs. Both coordinates are signed in little-endian limb order. -/
def messages : Fin 6 → BLSScalar :=
  Fin.cases 37200 (Fin.cases 1 fun j : Fin 4 =>
    ((signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d).issuedLimbs.getD j.val 0 : BLSScalar))

theorem messages_date : (messages d 0).val = 37200 := rfl

theorem messages_seed : messages d 1 = 1 := rfl

/-- All four device limbs survive the scalar encoding, without reduction
modulo the BLS group order or use of the fallback value. -/
theorem messages_limbs :
    List.ofFn (fun j : Fin 4 => (messages d j.succ.succ).val) =
      (signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d).issuedLimbs := by
  let enrollment := signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d
  have length : enrollment.issuedLimbs.length = 4 := enrollment.issued.2.1
  apply List.ext_getElem (by simpa only [List.length_ofFn] using length.symm)
  intro j _ hj
  rw [List.getElem_ofFn]
  change (enrollment.issuedLimbs.getD j 0 : BLSScalar).val = _
  rw [List.getD_eq_getElem _ _ hj]
  exact ZMod.val_natCast_of_lt ((enrollment.issued.2.2.1 _ (List.getElem_mem hj)).trans (by decide))

/-- The signed suffix is a canonical device encoding of the public
point belonging to this exact private key. -/
theorem messages_canonical :
    let limbs := List.ofFn (fun j : Fin 4 => (messages d j.succ.succ).val)
    IsDeviceEncoding 128 limbs ∧
      p256CanonicalCoordinates (d.val • p256Generator) = some (keyXY 128 limbs) := by
  dsimp only
  rw [messages_limbs]
  let enrollment := signingKeyEnrollment 128 (Or.inr (Or.inr rfl)) d
  exact ⟨enrollment.issued, enrollment.publicPoint⟩

variable (gen : SigGens BlsG1 6) (domain x e : BLSScalar)

/-- The issuer signs the complete vector in the registered domain. -/
noncomputable def credential : G1.PrivateCredential 6 :=
  ⟨messages d, (x + e)⁻¹ • Bm gen domain (messages d), e, d.val⟩

theorem credential_signature (invertible : x + e ≠ 0)
    (nonzero : Bm gen domain (messages d) ≠ 0) :
    let w := credential d gen domain x e
    SigEq gen domain x w.messages w.signaturePoint w.signatureExponent :=
  G1.sigEq_of_inverse gen domain x e (messages d) invertible nonzero

end DeviceBinding.AcceptedTranscript.FourWallet
