-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Count
import StarSharp.Defs
import Star.Table.Core

/-! # Charging the first-accepting loss to a query position -/

open ENNReal
namespace Socket.FirstAccepting
open Star

variable {α Chal : Type} [Fintype Chal] [Nonempty Chal] {n m : ℕ}

/-- On each line the accepting centres carry weights ℓ divided by the size of the
local accepting set. Star's multiplicity count bounds their total at each position. -/
theorem positionLoss_le (T : (Fin n → Chal) → α)
    (acc : (Fin n → Chal) → α → Bool) (idx : Fin m → α → Option (Fin n))
    (ver : Fin m → α → Chal → Bool) (d ℓ : ℕ) (j : Fin n)
    (ht : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (hd : PosMult T idx d) :
    ∑ c, (Fintype.card (Fin n → Chal) : ℝ≥0∞)⁻¹ *
      ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
        (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0)
      ≤ (d * ℓ : ℝ≥0∞) / Fintype.card Chal := by
  classical
  let J := fun i c => acc c (T c) = true ∧ idx i (T c) = some j
  have h := avg_cost_mult_le (fun i c => goodSet T idx ver i j c) j
    (fun i c y => goodSet_update T idx ver i j c y) d J
    (fun i c hc => by simp [goodSet, goodX_centre T acc idx ver ht hc.1 hc.2])
    (fun c => (Set.ncard_le_ncard fun i hi => by
      obtain ⟨x, hx⟩ := hi
      exact ⟨x, hx.2⟩).trans (hd j c))
  let scale := (ℓ : ℝ≥0∞) / Fintype.card Chal
  have hscale : scale * (Fintype.card Chal : ℝ≥0∞) = ℓ := by
    rw [show scale = (ℓ : ℝ≥0∞) * (Fintype.card Chal : ℝ≥0∞)⁻¹ from rfl, mul_assoc,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have term (c : Fin n → Chal) (i : Fin m) :
      (if J i c then (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) =
      scale * (if J i c then (Fintype.card Chal : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
    by_cases hj : J i c <;> simp only [hj, ↓reduceIte, mul_zero]
    rw [← mul_div_assoc, hscale]
  change ∑ c, _ * ∑ i, (if J i c then _ else 0) ≤ _
  simp_rw [term]
  rw [← Finset.mul_sum] at h
  simp only [← Finset.mul_sum]
  rw [mul_left_comm _ scale]
  calc _ ≤ scale * d := mul_le_mul_right h _
    _ = _ := by unfold scale; simp only [div_eq_mul_inv]; ac_rfl

end Socket.FirstAccepting
