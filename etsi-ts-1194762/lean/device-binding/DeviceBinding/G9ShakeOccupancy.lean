-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9OccupancyProbability
import DeviceBinding.G9DeviceHeavy

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay.ShakeFork SharedShaReplay.FourEntry.PublicFour

def rootLimit (k : ℕ) := 2 * 2^128 + k

private theorem equality_hits {D W : Type} [Fintype D] [DecidableEq W]
    (f : D → W) (y : W) :
    (Finset.univ.filter fun d => f d = y).card = hits (fun _ => {y}) f := by
  unfold hits
  congr 1
  ext d
  simp

private theorem bucket_rare {D W : Type} [Fintype D] [DecidableEq D] [Fintype W]
    [Nonempty W] [DecidableEq W] (k U : ℕ) (pos : 0 < U)
    (mass : Fintype.card D ≤ U * Fintype.card W) :
    Small k (Fintype.card W) (fun u : D → W => ¬ ∀ y,
      (Finset.univ.filter fun d => u d = y).card ≤ 2*U+k) := by
  have a := simultaneously (D := D) (fun y : W => fun _ => {y}) k U pos (by
    intro y
    simpa only [Finset.card_singleton,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one]
      using mass)
  apply a.mono
  intro u bad
  push Not at bad
  obtain ⟨y,hy⟩ := bad
  refine ⟨y,?_⟩
  rw [← equality_hits u y]
  exact hy.le

/-- All 128-bit targets are bounded with a single exceptional event. -/
theorem shake_rare (k : ℕ) : Small k (2^128) (fun u : DigestWords => ¬ DeviceFibres u (rootLimit k)) := by
  have cards : Fintype.card BindingDigest ≤ 2^128 * Fintype.card Prefix128 := by
    rw [show Fintype.card BindingDigest = 2^256 from Fintype.card_fin _,
        show Fintype.card Prefix128 = 2^128 from Fintype.card_fin _]
    exact le_of_eq (by rw [← pow_add])
  have b := bucket_rare k _ (by exact Nat.pow_pos (by decide)) cards
  rw [show Fintype.card Prefix128 = 2^128 from Fintype.card_fin _] at b
  exact b

private theorem rate (a b : ℕ) :
    ((2 ^ a : ℕ) : ℝ≥0∞) / 2^(a+b) ≤ 1 / 2^b := by
  rw [ENNReal.div_le_iff (by positivity) (ENNReal.pow_ne_top (by norm_num)),
    div_eq_mul_inv, one_mul, mul_comm ((2 : ℝ≥0∞)^b)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (ENNReal.pow_ne_top (by norm_num)))]
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_add]

theorem shake_384 :
    Pr{let u ← $ᵗ DigestWords}[¬ DeviceFibres u (3 * 2^128)] ≤ 1 / 2^256 := by
  have large : rootLimit 384 ≤ 3*2^128 := by unfold rootLimit; decide
  have h : Small 384 (2^128) (fun u : DigestWords => ¬ DeviceFibres u (3 * 2^128)) :=
    (shake_rare 384).mono (fun _ bad good => bad (fun y => (good y).trans large))
  exact ((small_pr_iff _).mp h).trans (rate 128 256)

end
end DeviceBinding.Occupancy
