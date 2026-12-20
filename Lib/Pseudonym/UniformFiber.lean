-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Mathlib.Algebra.Module.Torsion.Field
import Mathlib.SetTheory.Cardinal.Finite
import VCVio.OracleComp.Constructions.SampleableType.Measure

open OracleComp ENNReal

namespace Pseudonym

/-- Translating a fiber along a direction with nonzero image gives |F| disjoint copies.
This bounds both the mask abort probability and the first-message guessing probability. -/
theorem uniform_linear_fiber_le {F V W : Type} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] [SampleableType V]
    [AddCommGroup W] [Module F W] (L : V →ₗ[F] W) (d : V) (hd : L d ≠ 0) (t : W) :
    Pr{let x ← $ᵗ V}[L x = t] ≤ (Fintype.card F : ℝ≥0∞)⁻¹ := by
  classical
  let Fiber := {v : V // L v = t}
  let shift (p : Fiber × F) : V := p.1.val + p.2 • d
  have himg (v : Fiber) (r : F) : L (shift (v, r)) = t + r • L d := by
    simp only [shift, map_add, map_smul, v.property]
  have inj : Function.Injective shift := by
    rintro ⟨v, r⟩ ⟨w, s⟩ h
    have e := congrArg L h
    simp only [himg] at e
    have eq := smul_left_injective F hd (add_left_cancel e)
    subst s
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  have hc := Nat.card_le_card_of_injective shift inj
  have hcount : (Finset.univ.filter fun v => L v = t).card * Fintype.card F ≤ Fintype.card V := by
    rw [← Nat.subtype_card (p := fun v => L v = t) _ (by simp)]
    simpa only [Nat.card_prod, Nat.card_eq_fintype_card (α := F),
      Nat.card_eq_fintype_card (α := V), Fiber] using hc
  have hcast : ((Finset.univ.filter fun v => L v = t).card : ℝ≥0∞) * Fintype.card F ≤
      Fintype.card V := by exact_mod_cast hcount
  have hq : (Fintype.card F : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  rw [SampleableType.prEvent_uniformSample]
  apply ENNReal.div_le_of_le_mul
  calc
    _ = (((Finset.univ.filter fun v => L v = t).card : ℝ≥0∞) * Fintype.card F) *
          (Fintype.card F : ℝ≥0∞)⁻¹ := (ENNReal.mul_inv_cancel_right hq (by simp)).symm
    _ ≤ (Fintype.card V : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := mul_le_mul' hcast le_rfl
    _ = _ := mul_comm _ _

end Pseudonym
