/-
Copyright (c) 2026 Quang Dao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
Modified by The SIROS Foundation, 2026: the affine form (the fixed generator in the basis, with
its coefficient `a none`) of `DiscreteLogRelation.experiment_le` and of its private lemma
`programmed_eq`, for `affExperiment` and `affReduction` of Agm/RelDL.lean.
-/
-- SPDX-License-Identifier: Apache-2.0
import Agm.RelDL

/-!
# P5.2 The affine relation experiment reduces to DL (`affExperiment_le`)

Jaeger and Tessaro's Lemma 3 (ePrint 2020/1213) with the fixed generator `g` in the basis: an
affine relation `a none·g + Σ_i a_i·t_i = 0` (`a ≠ 0`) among uniform multiples `t_i` of `g` gives
the discrete logarithm of `Z` through `affReduction`, except with probability `1/N`. With `t_i`
programmed as `x_i·g + y_i·Z`, the mask `y` is independent of the adversary's view
(`aff_programmed_eq`); if `Σ_i a_i·y_i ≠ 0` the reduction solves for `z`, and if all `a_i` are `0`
then `a none·g = 0` forces `a = 0`.
-/

namespace Agm

open OracleComp OracleSpec
open scoped ENNReal

variable {F G ι : Type} [Field F] [AddCommGroup G] [Module F G] [Fintype ι]

omit [Fintype ι] in
/-- Programming the basis with a hidden mask: a uniform basis and an independent mask. -/
theorem aff_programmed_eq [SampleableType (ι → F)] (g : G) (adv : AffAdversary F G ι) (z : F) :
    (do
      let x ← $ᵗ (ι → F)
      let y ← $ᵗ (ι → F)
      let a ← adv g (fun i => x i • g + y i • (z • g))
      pure (x, y, a)) =ᵈ
    (do
      let t ← $ᵗ (ι → F)
      let a ← adv g (fun i => t i • g)
      let y ← $ᵗ (ι → F)
      pure ((fun i => t i - y i * z), y, a)) := by
  let f := fun (x y : ι → F) => do
    let a ← adv g (fun i => x i • g + y i • (z • g))
    (pure (x, y, a) : ProbComp _)
  let k := fun (t y : ι → F) => do
    let a ← adv g (fun i => t i • g)
    (pure ((fun i => t i - y i * z), y, a) : ProbComp _)
  have hshift (y : ι → F) :
      (($ᵗ (ι → F)) >>= fun x => f x y) =ᵈ (($ᵗ (ι → F)) >>= fun t => k t y) := by
    have hb : Function.Bijective (fun t : ι → F => fun i => t i - y i * z) := by
      constructor
      · intro t u h
        funext i
        exact (sub_left_inj).mp (congrFun h i)
      · intro x
        exact ⟨fun i => x i + y i * z, by funext i; simp⟩
    have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective hb).bind_left
      (fun x => f x y)
    simpa only [f, k, bind_map_left, smul_smul, ← add_smul, sub_add_cancel] using h.symm
  exact (OracleComp.EvalDistEq.bind_bind_swap _ _ f).trans
    ((EvalDistEq.bind_right _ hshift).trans
      ((OracleComp.EvalDistEq.bind_bind_swap _ _ (fun y t => k t y)).trans
        (EvalDistEq.bind_right _ (fun t => OracleComp.EvalDistEq.bind_bind_swap
          ($ᵗ (ι → F)) (adv g (fun i => t i • g))
          (fun y a => pure ((fun i => t i - y i * z), y, a))))))

/-- **The affine relation experiment reduces to DL**, with additive loss `1/N`. -/
theorem affExperiment_le [FinEnum ι] [SampleableType F] [Fintype F] [DecidableEq F]
    [DecidableEq G] (g : G) (hg : g ≠ 0) (adv : AffAdversary F G ι) :
    Pr{let b ← affExperiment g adv}[b = true] ≤
      Pr{let b ← DiffieHellman.dlogExperiment g (affReduction adv)}[b = true] +
        1 / Fintype.card F := by
  let R : ProbComp (F × (ι → F) × (ι → F) × (Option ι → F)) := do
    let z ← $ᵗ F
    let t ← $ᵗ (ι → F)
    let a ← adv g (fun i => t i • g)
    let y ← $ᵗ (ι → F)
    pure (z, t, y, a)
  let win := fun w : F × (ι → F) × (ι → F) × (Option ι → F) =>
    w.2.2.2 ≠ 0 ∧ w.2.2.2 none + ∑ i, w.2.2.2 (some i) * w.2.1 i = 0
  let success := fun w : F × (ι → F) × (ι → F) × (Option ι → F) =>
    (if ∑ i, w.2.2.2 (some i) * w.2.2.1 i ≠ 0 then
      -(w.2.2.2 none + ∑ i, w.2.2.2 (some i) * (w.2.1 i - w.2.2.1 i * w.1)) /
        (∑ i, w.2.2.2 (some i) * w.2.2.1 i) else 0) = w.1
  have hgroup (t : ι → F) (a : Option ι → F) :
      (a none • g + ∑ i, a (some i) • (t i • g) = 0) ↔ a none + ∑ i, a (some i) * t i = 0 := by
    rw [show a none • g + ∑ i, a (some i) • (t i • g) = (a none + ∑ i, a (some i) * t i) • g by
      simp only [smul_smul, Finset.sum_smul, add_smul]]
    exact ⟨fun h => smul_left_injective F hg (h.trans (zero_smul F g).symm),
      fun h => by rw [h, zero_smul]⟩
  have hw : Pr{let w ← R}[win w] = Pr{let b ← affExperiment g adv}[b = true] := by
    simp only [R, win, affExperiment, prEvent_norm, decide_eq_true_eq, hgroup]
    simp only [← bind_pure_comp, OracleComp.prEvent_bind_const]
    apply prEvent_bind_congr_of_support
    intro t _
    apply prEvent_bind_congr_of_support
    intro a _
    exact OracleComp.prEvent_bind_const _ _
  have hs : Pr{let w ← R}[success w] =
      Pr{let b ← DiffieHellman.dlogExperiment g (affReduction adv)}[b = true] := by
    simp only [R, success, DiffieHellman.dlogExperiment, affReduction, prEvent_norm,
      decide_eq_true_eq]
    apply prEvent_bind_congr_of_support
    intro z _
    have h := (aff_programmed_eq g adv z).prEvent_eq (fun w =>
      (if ∑ i, w.2.2 (some i) * w.2.1 i ≠ 0 then
        -(w.2.2 none + ∑ i, w.2.2 (some i) * w.1 i) / (∑ i, w.2.2 (some i) * w.2.1 i)
        else 0) = z)
    simpa only [prEvent_norm] using h.symm
  have hextract (z : F) (t y : ι → F) (a : Option ι → F)
      (ht : a none + ∑ i, a (some i) * t i = 0) (hy : ∑ i, a (some i) * y i ≠ 0) :
      -(a none + ∑ i, a (some i) * (t i - y i * z)) / (∑ i, a (some i) * y i) = z := by
    rw [show a none + ∑ i, a (some i) * (t i - y i * z) =
      (a none + ∑ i, a (some i) * t i) - (∑ i, a (some i) * y i) * z by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]; ring]
    rw [ht, zero_sub, neg_neg, mul_div_cancel_left₀ _ hy]
  have hb : Pr{let w ← R}[win w ∧ ¬ success w] ≤ (1 : ℝ≥0∞) / Fintype.card F := by
    have bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop)
        (h : ∀ x, prEvent (f x) ≤ (1 : ℝ≥0∞) / Fintype.card F) :
        prEvent (mx >>= f) ≤ (1 : ℝ≥0∞) / Fintype.card F := by
      simpa only [id_map] using prEvent_bind_le_of_forall_le mx f id
        (fun x => by simpa only [id_map] using h x)
    simp only [R, prEvent_norm]
    apply bind_le
    intro z
    apply bind_le
    intro t
    apply bind_le
    intro a
    by_cases ha : (fun i => a (some i)) = 0
    · have h0 : ∀ i, a (some i) = 0 := fun i => congrFun ha i
      refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun y _ h => ?_) zero_le
      apply h.1.1
      funext o
      cases o with
      | none => simpa [h0] using h.1.2
      | some i => exact h0 i
    · refine (prEvent_mono ($ᵗ (ι → F) : ProbComp _)
        (fun y => win (z, t, y, a) ∧ ¬ success (z, t, y, a))
        (fun y => ∑ i, a (some i) * y i = 0) ?_).trans
        (DiscreteLogRelation.prEvent_sum_mul_eq_zero_le (fun i => a (some i)) ha)
      intro y h
      by_contra hy
      exact h.2 (by simpa only [success, ite_eq_left hy] using hextract z t y a h.1.2 hy)
  rw [← hw, ← hs]
  exact (prEvent_le_prEvent_add_prEvent_and_not R win success).trans (add_le_add le_rfl hb)

end Agm
