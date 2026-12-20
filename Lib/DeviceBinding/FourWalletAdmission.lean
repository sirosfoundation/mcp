-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredPrivacy
import DeviceBinding.G2RegisteredOpenings

/-! # Admission of one signed credential for all clean wallet preparations -/

namespace DeviceBinding.AcceptedTranscript.G1

open G2 Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

/-- The registered second generator is a finite point. -/
theorem tomHT_ne_zero : tomHT ≠ 0 :=
  WeierstrassCurve.Affine.Point.some_ne_zero _

/-- The concrete curve has too few points to contain two independent
TomScalar directions. This gives existence without computing a discrete log. -/
theorem tomHT_span (Q : TomPoint) : ∃ f : TomScalar, Q = f • tomHT := by
  by_contra outside
  let pair (v : TomScalar × TomScalar) := v.1 • Q + v.2 • tomHT
  have inj : Function.Injective pair := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    change a • Q + b • tomHT = c • Q + d • tomHT at eq
    by_cases h : a = c
    · subst c
      exact Prod.ext rfl (smul_left_injective TomScalar tomHT_ne_zero (add_left_cancel eq))
    · have diff : (a - c) • Q = (d - b) • tomHT := by
        rw [sub_smul, sub_smul]
        exact sub_eq_sub_iff_add_eq_add.mpr (eq.trans (add_comm _ _))
      apply False.elim
      apply outside
      refine ⟨(a - c)⁻¹ * (d - b), ?_⟩
      rw [mul_smul, ← diff, inv_smul_smul₀ (sub_ne_zero.mpr h)]
  let b := (tomBInteger : TomCoordinate)
  let _ : Finite TomPoint := ShortCurveOrder.finite b
  have upper : Nat.card TomPoint ≤ 2 * tomBasePrime + 1 := ShortCurveOrder.card_le b
  have lower := Nat.card_le_card_of_injective pair inj
  rw [Nat.card_prod, Nat.card_zmod] at lower
  exact (by decide : ¬ tomOrder * tomOrder ≤ 2 * tomBasePrime + 1) (lower.trans upper)

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm}

/-- The algebraic issuer can compute the signature from one nonidentity
signed point and an invertible denominator. -/
theorem sigEq_of_inverse (gen : SigGens BlsG1 L) (domain x e : BLSScalar)
    (messages : Fin L → BLSScalar) (invertible : x + e ≠ 0) (nonzero : Bm gen domain messages ≠ 0) :
    SigEq gen domain x messages ((x + e)⁻¹ • Bm gen domain messages) e := by
  have equation := smul_inv_smul₀ invertible (Bm gen domain messages)
  refine ⟨?_, equation⟩
  intro h
  exact nonzero (equation.symm.trans (by rw [h, smul_zero]))

namespace PublicParameters

variable (pub : PublicParameters ctx U) (w : PrivateCredential L)

/-- With no disclosed messages the simulation and the actual wallet
give the same disclosed vector for every signed credential. -/
theorem disclosedMatches_hidden (hidden : ∀ i, pub.shown i = false) (empty : ctx.disclosed = []) :
    pub.disclosedMatches w := by
  funext i
  simp [publicDisclosed, hidden, empty]

/-- At one coefficient the evaluation is independent of the scope scalar. -/
theorem nymMatches_one {pm : PolynomialPseudonymPortConfig N 1}
    {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)
    (w : PrivateCredential L)
    (nym : w.messages (base.bbsPortRequest.indexes (pm.positions 0)) • pm.scopePoint = pub.nym) :
    pub.nymMatches w := by
  change Pseudonym.polynomialValue pm.scopeScalar
    (fun i : Fin 1 => w.messages (base.bbsPortRequest.indexes (pm.positions i))) • pm.scopePoint = pub.nym
  simpa [Pseudonym.polynomialValue] using nym

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private theorem ofFn_cast {m n : Nat} (h : m = n) (v : Fin n → Nat) :
    List.ofFn (fun j => v (Fin.cast h j)) = List.ofFn v := by
  subst m
  rfl

/-- A single credential supplies every witness, for *any* core blinding vector
whose commitments pass the identity check. The enrollment list is read in
the order of the registered device positions in that signed vector. -/
theorem admitted_of_credential (x : BLSScalar)
    (signature : SigEq base.generators pub.domain x w.messages w.signaturePoint w.signatureExponent)
    (key : x • pub.bp₂ = base.issuer)
    (exponent : w.signatureExponent ≠ 0)
    (signed : Bm base.generators pub.domain w.messages ≠ 0)
    (lower : date.lo ≤ (w.messages (base.bbsPortRequest.indexes date.position)).val)
    (upper : (w.messages (base.bbsPortRequest.indexes date.position)).val ≤ date.hi)
    (positive : 1 ≤ k)
    (seeds : ∀ i, w.messages (base.bbsPortRequest.indexes (pm.positions i)) ≠ 0)
    (nym : pub.nymMatches w) (nonzero : pub.nym ≠ 0) (distinct : pub.nym ≠ pm.basePoint)
    (device : w.deviceSecret ≠ 0)
    (enrolled : DeviceEnrollment base.transfer.bx (w.deviceSecret • p256Generator))
    (limbsMatch : List.ofFn (fun j =>
      (w.messages (base.bbsPortRequest.indexes (base.layout.layout.position j))).val) =
        enrolled.issuedLimbs) :
    pub.admitted w x := by
  have issuer : x ≠ 0 := by
    intro hx
    rw [hx, zero_smul] at key
    exact ctx.issuerNonidentity (congrArg Subtype.val key.symm)
  have scope : pm.scopePoint ≠ 0 := by
    intro h
    apply nonzero
    unfold nymMatches at nym
    rw [← nym, h, smul_zero]
  have bp : pm.basePoint ≠ 0 := fun h =>
    (readBlsG1_checked pm.basePointRead).2.1 rfl (congrArg Subtype.val h)
  intro r D clean
  let core := (pub.issued w r).core
  let h := pub.holder w r D
  let count := ctx.deviceContext_length D pub.deviceCap pub.transferSets pub.digest
  refine ⟨?_, rfl, clean, lower, upper, ?_, ?_, ?_⟩
  · exact (pub.issued w r).related h.request pub.plan x w.signatureExponent w.signaturePoint
      signature key issuer exponent signed rfl
  · apply core.pseudonym_validWitness base.pedersen pm h.digest ctx.nonce _ seeds
    exact ⟨positive, pm.countBound, scope, bp, ne_of_eq_of_ne nym nonzero, ne_of_eq_of_ne nym distinct⟩
  · exact ⟨base.layout.layout.position ∘ Fin.cast count, ⟨rfl, rfl⟩,
      ctx.deviceContext_commitment D pub.deviceCap pub.transferSets pub.digest, fun _ => rfl, fun _ => rfl⟩
  · obtain ⟨f, hf⟩ := pub.cyclic.surjective base.pedersen.Y0
    exact registeredDeviceWitness_admitted ctx core pub.deviceCap pub.transferSets pub.digest
      w.deviceSecret device enrolled
      ((ofFn_cast count (fun j =>
        (w.messages (base.bbsPortRequest.indexes (base.layout.layout.position j))).val)).trans limbsMatch)
      ⟨f, hf.symm⟩ (tomHT_span tomGT)

end PublicParameters
end DeviceBinding.AcceptedTranscript.G1
