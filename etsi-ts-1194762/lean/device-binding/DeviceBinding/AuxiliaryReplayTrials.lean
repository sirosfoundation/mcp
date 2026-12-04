-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryReplayAvailability
import Mathlib.Data.Fintype.BigOperators

/-! A bounded search for an auxiliary partner with independent replacement
words. Each predicate evaluation checks one replay of the same original. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryTrials

def firstPassing {W : Type} {T : Nat} (test : W → Bool) (draws : Fin T → W) : Option W :=
  (List.ofFn draws).find? test

theorem firstPassing_none {W : Type} {T : Nat} (test : W → Bool) (draws : Fin T → W) :
    firstPassing test draws = none ↔ ∀ i, test (draws i) = false := by
  simp [firstPassing, List.find?_eq_none]

theorem firstPassing_sound {W : Type} {T : Nat} (test : W → Bool) (draws : Fin T → W) (w : W)
    (found : firstPassing test draws = some w) : test w = true :=
  List.find?_some found

theorem count_misses {W : Type} [Fintype W] [DecidableEq W]
    (test : W → Bool) (T : Nat) :
    (Finset.univ.filter fun draws : Fin T → W => firstPassing test draws = none).card =
      (Fintype.card W - (Finset.univ.filter fun w => test w = true).card)^T := by
  classical
  let good := Finset.univ.filter fun w => test w = true
  have eq : (Finset.univ.filter fun draws : Fin T → W => firstPassing test draws = none) =
      Fintype.piFinset (fun _ : Fin T => goodᶜ) := by
    ext draws
    simp [firstPassing_none, good]
  rw [eq, Fintype.card_piFinset_const, Finset.card_compl]

/-- Count all accepting originals whose finite search exhausts its budget.
If at most B originals have at most h good words, divide the RHS by the full
number of originals and N^T to obtain a probability bound. -/
theorem failed_search_count {C W : Type} [Fintype W] [DecidableEq W]
    (acc : Finset C) (test : C → W → Bool) (h T B : Nat)
    (rareBound : (acc.filter fun c => (Finset.univ.filter fun w => test c w = true).card ≤ h).card ≤ B) :
    (∑ c ∈ acc, (Finset.univ.filter fun draws : Fin T → W => firstPassing (test c) draws = none).card) ≤
      B * (Fintype.card W)^T + acc.card * (Fintype.card W - (h+1))^T := by
  classical
  let rare := acc.filter fun c => (Finset.univ.filter fun w => test c w = true).card ≤ h
  let misses := fun c => (Finset.univ.filter fun draws : Fin T → W => firstPassing (test c) draws = none).card
  let tail := (Fintype.card W - (h+1))^T
  have part (c) (hc : c ∈ acc) : misses c ≤ (if c ∈ rare then (Fintype.card W)^T else 0) + tail := by
    dsimp only [misses]
    rw [count_misses]
    by_cases hr : c ∈ rare
    · rw [ite_eq_left hr]
      exact Nat.le_add_right_of_le (Nat.pow_le_pow_left (Nat.sub_le _ _) _)
    · rw [ite_eq_right hr, Nat.zero_add]
      have more : h < (Finset.univ.filter fun w => test c w = true).card := by
        exact Nat.lt_of_not_ge (fun small => hr (Finset.mem_filter.mpr ⟨hc, small⟩))
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left more _) _
  calc
    _ ≤ ∑ c ∈ acc, ((if c ∈ rare then (Fintype.card W)^T else 0) + tail) := Finset.sum_le_sum part
    _ = rare.card * (Fintype.card W)^T + acc.card * tail := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter]
      have sub : acc.filter (· ∈ rare) = rare := by
        ext c
        exact Finset.mem_filter.trans ⟨And.right, fun hr => ⟨(Finset.mem_filter.mp hr).1,hr⟩⟩
      simp only [sub, Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ rareBound) _

end DeviceBinding.SharedShaReplay.AuxiliaryTrials
