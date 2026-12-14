-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9HeavyTables

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry SharedShaReplay.ShakeFork
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells

theorem weight_le (limbs : ℕ) (bound : limbs ≤ 65536) : weight limbs ≤ 2^272 := by
  refine le_trans (b := weight 65536) ?_ (by decide)
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ bound) _) _

theorem limits_528 :
    rootLimit 528 ≤ 3 * 2^128 ∧ fieldLimit 528 ≤ 5 * 2^128 := by decide

private theorem reserve (x : ℕ) (hx : x ≤ 2^272) :
    (x : ℝ≥0∞) / 2^528 ≤ 1 / 2^256 := by
  have cast : (x : ℝ≥0∞) ≤ 2^272 := by exact_mod_cast hx
  refine (ENNReal.div_le_div_right cast _).trans ?_
  rw [ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by norm_num)),
    div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ≥0∞)^256)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (ENNReal.pow_ne_top (by norm_num))),
    ← pow_add]

variable (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (size : cfg.limbs * cfg.reps ≤ 65536) (entropy : 128 ≤ cfg.bits * cfg.reps)
    (K : Finset ByteArray) (covers : deviceKeys cfg ⊆ K)

include size entropy covers in
theorem good_528 :
    Pr{let e ← $ᵗ (Environment K)}[¬ Good K cfg fits 528 e] ≤ 1 / 2^256 := by
  have pos : 1 ≤ cfg.reps := by
    by_contra! h
    rw [show cfg.reps = 0 by omega, Nat.mul_zero] at entropy
    omega
  have limbs := (Nat.le_mul_of_pos_right cfg.limbs pos).trans size
  exact ((small_pr_iff _).mp (good_except cfg fits size entropy K covers 528)).trans
    (reserve _ (weight_le _ limbs))

/-- The selected support size, numbering and experiment can all
depend on the early tables. Keep those tables in the joint output. -/
def after {D : Type} [SampleableType D] {X : D → Type}
    (E : (d : D) → ProbComp (X d)) : ProbComp (Sigma X) :=
  ($ᵗ D) >>= fun d => Sigma.mk d <$> E d

include fits size entropy covers in
theorem heavy_528 {A : Type} {b n : Environment K → ℕ}
    (C : (e : Environment K) → Cover (b e))
    (number : (e : Environment K) → Coordinate (b e) ≃ Fin (n e))
    (dev : Environment K → A → DeviceFrame) (G : Environment K → PublicShake)
    (E : (e : Environment K) → ProbComp (Response (n e) A)) :
    Pr{let z ← after (X := fun e => Response (n e) A) E}[
      Heavy (C z.1) (number z.1) (extend K z.1.1) (dev z.1)
        {cfg with shake := joinedShake (G z.1) z.1.2} (limit cfg 528) z.2] ≤ 1 / 2^256 := by
  unfold after
  refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun e => ¬ Good K cfg fits 528 e)
    _ (ε := 0) ?_).trans ?_
  · intro e _ h
    rw [prEvent_map]
    exact ((prEvent_eq_zero_iff _ _).mpr
      (fun z _ => (not_not.mp h).not_heavy (C e) (number e) (dev e) (G e) z)).le
  · rw [add_zero]
    exact good_528 cfg fits size entropy K covers

end
end DeviceBinding.Occupancy
