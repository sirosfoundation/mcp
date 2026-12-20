-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import DeviceBinding.ScalarMultiplication
public import DeviceBinding.Signature

/-! # Scalar multiplication from a SHAKE bit fork

The bit fork supplies the two openings of U and V. Point addition can be
certified by separate accepting responses for the same commitments and
announcement. The ECDSA candidate uses the multipliers from the bit fork. -/

@[expose] public section

namespace DeviceBinding

variable {F N Tom P : Type*} [Field F] [Field N] [AddCommGroup Tom] [Module F Tom]
  [AddCommGroup P] [Module N P]

/-- In the same round, the bit openings and the PA responses need only refer to
the same commitments and announcement. The PA pair may use different transcripts
from the bit fork. The relevant openings for a collision are explicit. -/
theorem smExtract_chord_of_pa_pair {GT HT : Tom} {K W : P} {C_W : Tom × Tom} {first : SMFirst Tom}
    {bitE0 bitE1 e0 e1 : F} {r0 r1 : SMResponse F} {pa0 pa1 : PAResponse F} {rW : F × F}
    (model : AffineChordModel F P)
    (h0 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 0 bitE0 r0)
    (h1 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 1 bitE1 r1)
    (hpa0 : PAVerify GT HT (first.paCommitments C_W) first.pa e0 pa0)
    (hpa1 : PAVerify GT HT (first.paCommitments C_W) first.pa e1 pa1)
    (he : e0 ≠ e1) (h3 : (3 : F) ≠ 0) (hW : W ≠ 0)
    (hOpenW : tomCommitPoint GT HT (model.coordinates W) rW = C_W) :
    let U := (r0.alpha : N) • K
    let V := (r1.alpha : N) • K
    let w := paExtract e0 e1 pa0 pa1
    let o := paCoordinateOpenings w (smYOpening w (model.coordinates U) r0)
    let expected := smExpectedOpenings (model.coordinates W) (model.coordinates V)
      (model.coordinates U) rW r1.blindings r0.blindings
    W + V = U ∨ ∃ pair ∈ smCollisionCandidates w o expected, TomBindingCollision GT HT pair.1 pair.2 := by
  let certified0 : SMResponse F := { r0 with pa := pa0 }
  let certified1 : SMResponse F := { r1 with pa := pa1 }
  have check0 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 0 e0 certified0 :=
    ⟨h0.alphaNonzero, h0.alphaCanonical, h0.bitValid, h0.pointNonidentity, h0.openingCheck, hpa0⟩
  have check1 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 1 e1 certified1 :=
    ⟨h1.alphaNonzero, h1.alphaCanonical, h1.bitValid, h1.pointNonidentity, h1.openingCheck, hpa1⟩
  simpa only [certified0, certified1, smYOpening] using
    smExtract_chord model check0 check1 he h3 hW hOpenW

/-- The candidate uses only the two actual response scalars and the announced
point. On the signature branch verification reconstructs that exact point. -/
theorem smShakeFork_signature_or_collision {GT HT : Tom} {K W G Q : P}
    {r0 r1 : SMResponse F} (xModOrder : P → N) (h : N)
    (hK : K ≠ 0) (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (h / xModOrder K) • G = W)
    (chord : W + (r1.alpha : N) • K = (r0.alpha : N) • K ∨
      ∃ pair : (F × F) × (F × F), TomBindingCollision GT HT pair.1 pair.2) :
    let r := xModOrder K
    let s := ((r0.alpha : N) - (r1.alpha : N)) * r
    (SignatureValid xModOrder G Q h r s ∧ (h / s) • G + (r / s) • Q = K) ∨
      ∃ pair : (F × F) × (F × F), TomBindingCollision GT HT pair.1 pair.2 := by
  rcases chord with equation | collision
  · exact Or.inl ⟨recoveredSignatureValid xModOrder hK hW hr link equation,
      recoveredSignaturePoint xModOrder hW hr link equation⟩
  · exact Or.inr collision

/-- In the shared-bit profile a bit flip also changes the PA challenge. -/
theorem smShakeFork_sharedBit_signature_or_collision {GT HT : Tom} {K W G Q : P}
    {C_W : Tom × Tom} {first : SMFirst Tom} {r0 r1 : SMResponse F} {rW : F × F}
    (model : AffineChordModel F P) (xModOrder : P → N) (h : N)
    (h0 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 0 0 r0)
    (h1 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 1 1 r1)
    (h3 : (3 : F) ≠ 0) (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (h / xModOrder K) • G = W)
    (hOpenW : tomCommitPoint GT HT (model.coordinates W) rW = C_W) :
    let r := xModOrder K
    let s := ((r0.alpha : N) - (r1.alpha : N)) * r
    (SignatureValid xModOrder G Q h r s ∧ (h / s) • G + (r / s) • Q = K) ∨
      ∃ pair : (F × F) × (F × F), TomBindingCollision GT HT pair.1 pair.2 := by
  have chord := smExtract_chord model h0 h1 zero_ne_one h3 hW hOpenW
  exact smShakeFork_signature_or_collision xModOrder h h0.base_nonidentity hW hr link
    (chord.imp_right fun ⟨pair, _, collision⟩ => ⟨pair, collision⟩)

/-- With separate PA the two physical responses can share the PA challenge.
An independent PA check for the same round at a different challenge supplies
the second response, without contributing to the ECDSA candidate. -/
theorem smShakeFork_separatePA_signature_or_collision {GT HT : Tom} {K W G Q : P}
    {C_W : Tom × Tom} {first : SMFirst Tom} {r0 r1 : SMResponse F} {rW : F × F}
    {physicalE certifierE : F} {certifierPA : PAResponse F}
    (model : AffineChordModel F P) (xModOrder : P → N) (h : N)
    (h0 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 0 physicalE r0)
    (h1 : SMRoundVerify (N := N) GT HT model.coordinates K C_W first 1 physicalE r1)
    (hCertifier : PAVerify GT HT (first.paCommitments C_W) first.pa certifierE certifierPA)
    (he : physicalE ≠ certifierE) (h3 : (3 : F) ≠ 0) (hW : W ≠ 0) (hr : xModOrder K ≠ 0)
    (link : Q + (h / xModOrder K) • G = W)
    (hOpenW : tomCommitPoint GT HT (model.coordinates W) rW = C_W) :
    let r := xModOrder K
    let s := ((r0.alpha : N) - (r1.alpha : N)) * r
    (SignatureValid xModOrder G Q h r s ∧ (h / s) • G + (r / s) • Q = K) ∨
      ∃ pair : (F × F) × (F × F), TomBindingCollision GT HT pair.1 pair.2 := by
  have chord := smExtract_chord_of_pa_pair model h0 h1 h0.paCheck hCertifier he h3 hW hOpenW
  exact smShakeFork_signature_or_collision xModOrder h h0.base_nonidentity hW hr link
    (chord.imp_right fun ⟨pair, _, collision⟩ => ⟨pair, collision⟩)

end DeviceBinding
