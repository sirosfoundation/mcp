-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.Perfect

/-!
# P1.35 The derived-challenge bridge: one coordinate of a uniform tuple

`coord_split`: a uniform tuple `d` with its coordinate `d i` has the distribution of a uniform
value `v` written into coordinate `i` of an independent uniform tuple. (Point masses: both give
`(f, w)` the mass `[f i = w] / |SubI|^|I|`; `card_update_eq`.)
-/

open OracleComp OracleSpec ENNReal

namespace Socket.Derived

variable {I SubI : Type} [Fintype I] [DecidableEq I] [Fintype SubI]

open Classical in
theorem card_update_eq (i : I) (w : SubI) (f : I → SubI) :
    (Finset.univ.filter fun d' : I → SubI => Function.update d' i w = f).card =
      if f i = w then Fintype.card SubI else 0 := by
  classical
  split_ifs with hw
  · have : (Finset.univ.filter fun d' : I → SubI => Function.update d' i w = f) =
        Finset.univ.image fun x => Function.update f i x := by
      ext d'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        refine ⟨d' i, funext fun j => ?_⟩
        by_cases e : j = i
        · subst e; simp
        · rw [Function.update_of_ne e, ← h, Function.update_of_ne e]
      · rintro ⟨x, rfl⟩
        rw [Function.update_idem, ← hw, Function.update_eq_self]
    rw [this, Finset.card_image_of_injective _ fun x y h => by
      simpa using congrFun h i, Finset.card_univ]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro d' _ h
    exact hw (by rw [← h, Function.update_self])

variable [SampleableType SubI]

/-- **One coordinate of a uniform tuple.** -/
theorem coord_split (i : I) :
    (($ᵗ SubI) >>= fun v => ($ᵗ (I → SubI)) >>= fun d' => pure (Function.update d' i v, v)) =ᵈ
      (($ᵗ (I → SubI)) >>= fun d => pure (d, d i)) := by
  classical
  refine evalDistEq_of_forall_eq _ _ fun fw => ?_
  obtain ⟨f, w⟩ := fw
  have hN : (Fintype.card SubI : ℝ≥0∞) ≠ 0 := by
    have : Nonempty SubI := inferInstance
    exact_mod_cast Fintype.card_ne_zero
  have hN' : (Fintype.card SubI : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, tsum_fintype, tsum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, prEvent_bind_eq_tsum,
    tsum_fintype, prEvent_pure, Prod.mk.injEq]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  simp only [← Finset.mul_sum]
  calc _ = (Fintype.card SubI : ℝ≥0∞)⁻¹ * ((Fintype.card (I → SubI) : ℝ≥0∞)⁻¹ *
        ∑ d' : I → SubI, if Function.update d' i w = f then 1 else 0) := by
        rw [Finset.sum_eq_single w]
        · simp only [and_true]
        · intro v _ hv
          simp [hv]
        · simp
    _ = (Fintype.card (I → SubI) : ℝ≥0∞)⁻¹ * (if f i = w then 1 else 0) := by
        rw [Finset.sum_boole]
        have hc := card_update_eq i w f
        rw [Finset.filter_congr_decidable] at hc ⊢
        rw [hc]
        split_ifs
        · rw [← mul_assoc, mul_comm _ (Fintype.card (I → SubI) : ℝ≥0∞)⁻¹, mul_assoc,
            ENNReal.inv_mul_cancel hN hN', mul_one]
        · simp
    _ = _ := by
        rw [Finset.sum_eq_single f]
        · by_cases h : f i = w <;> simp [h]
        · intro d _ hd
          simp [hd]
        · simp

end Socket.Derived
