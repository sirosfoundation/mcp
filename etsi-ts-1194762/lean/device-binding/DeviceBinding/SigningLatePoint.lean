-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningCollision

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

variable {F P : Type} [Field F] [AddCommGroup P] [Module F P]

/-- Reflection-equivalent signatures have the same or reflected verification point. -/
theorem verificationPoint_eq_or_neg_of_upToSign (G Q : P) (h : F) {a b : Signature F}
    (hs : UpToSign a b) :
    verificationPoint G Q h a = verificationPoint G Q h b ∨
      verificationPoint G Q h a = -verificationPoint G Q h b := by
  obtain ⟨ra, sa⟩ := a
  obtain ⟨rb, sb⟩ := b
  obtain ⟨hr, hsign⟩ := hs
  change ra = rb at hr
  subst rb
  change sa = sb ∨ sa = -sb at hsign
  rcases hsign with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (verificationPoint_reflect G Q h ra sb)

/-- Multiplication of a nonzero base by a field scalar is injective. -/
private theorem nonce_smul_injective (G : P) (hG : G ≠ 0) :
    Function.Injective (fun a : F => a • G) := by
  intro a b h
  change a • G = b • G at h

  have ha : (a - b) • G = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp ha).resolve_right hG)

variable [Fintype F]

open Classical in
/-- At most two usable nonces can reach a fixed point and its reflection. -/
theorem usableNonce_point_card (xModOrder : P → F) (G K : P) (hG : G ≠ 0) (d h : F) :
    (Finset.univ.filter fun nonce : ↥(usableNonces xModOrder G d h) =>
      nonce.val • G = K ∨ nonce.val • G = -K).card ≤ 2 := by
  let U := usableNonces xModOrder G d h
  let colliding : Finset ↥U := Finset.univ.filter fun nonce => nonce.val • G = K ∨ nonce.val • G = -K
  let tag : ↥U → Bool := fun nonce => decide (nonce.val • G = K)
  have he : (colliding : Set ↥U).InjOn tag := by
    intro a ha b hb htag
    have hpa := (Finset.mem_filter.mp (show a ∈ colliding from ha)).2
    have hpb := (Finset.mem_filter.mp (show b ∈ colliding from hb)).2
    apply Subtype.ext
    apply nonce_smul_injective G hG
    by_cases hA : a.val • G = K <;> by_cases hB : b.val • G = K
    · exact hA.trans hB.symm
    · simp [tag, hA, hB] at htag
    · simp [tag, hA, hB] at htag
    · exact (hpa.resolve_left hA).trans (hpb.resolve_left hB).symm
  have hc : colliding.card ≤ (Finset.univ : Finset Bool).card :=
    Finset.card_le_card_of_injOn tag (fun _ _ => Finset.mem_univ _) he
  simpa [colliding, U] using hc

open Classical in
/-- A fresh randomized signing call reaches a fixed K or its reflection with probability
at most two over the usable nonce count. The target signature may be chosen later. -/
theorem randomizedSign_point_collision_le (xModOrder : P → F) (G K : P) (hG : G ≠ 0) (d h : F) :
    Pr{let reply ← (randomizedSign xModOrder G d h)}[
      ∃ signature, reply = some signature ∧
        (verificationPoint G (d • G) h signature = K ∨ verificationPoint G (d • G) h signature = -K)] ≤
      2 / (Fintype.card ↥(usableNonces xModOrder G d h) : ℝ≥0∞) := by
  unfold randomizedSign
  split
  · rename_i hU
    let _ := SampleableType.finsetCoe _ hU
    simp only [prEvent_norm, Option.some.injEq, exists_eq_left']
    have he (nonce : ↥(usableNonces xModOrder G d h)) :
        verificationPoint G (d • G) h (signatureFromNonce xModOrder G d h nonce.val) = nonce.val • G := by
      apply signatureFromNonce_point
      simpa only [usableNonces, Finset.mem_filter, Finset.mem_univ, true_and] using nonce.property
    simp only [he, SampleableType.prEvent_uniformSample]
    exact ENNReal.div_le_div_right (by exact_mod_cast usableNonce_point_card xModOrder G K hG d h) _
  · simp

end DeviceBinding.Signing
