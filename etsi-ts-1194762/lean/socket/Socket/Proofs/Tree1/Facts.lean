-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Good

/-!
# P4.8 (XT₁) A bounded proof's numbers

For a proof with `Bounded ℓ` (and, for the constants, one round):
* `entry_exists`: it has an entry (a tree proof has at least one round);
* `slot_facts`: `need = sib·ell` with `ell ≤ ℓ`, and the first round's compatibility excludes
  each value itself and at most `ell` values per centre;
* `need_le_size`: `need ≤ ℓ·(K − 1)`, `K` the tree size (`2` for a pair);
* `need_div_le_kappa`: `need/N ≤ κ`, unless `κ = 1` (`κ = 1 − (1 − need/N)` truncated).
-/

open ENNReal

namespace Socket

variable {M : ℕ} {Chal Out : Type} [Fintype Chal]

theorem LayoutProof.entry_exists {ℓ : ℕ} (lp : LayoutProof M Chal Out) (hb : lp.Bounded ℓ) :
    ∃ i, lp.entry? = some i := by
  cases lp with
  | pair i _ => exact ⟨i, rfl⟩
  | tree μ rnd _ _ _ _ _ _ _ =>
    have h : 0 < μ := hb.1
    exact ⟨rnd ⟨0, h⟩, by simp [LayoutProof.entry?, h]⟩

theorem LayoutProof.slot_facts {ℓ : ℕ} (lp : LayoutProof M Chal Out) (hb : lp.Bounded ℓ) :
    ∃ el, lp.need = lp.sib * el ∧ (∀ x, lp.compat0 x x = false) ∧
      (∀ x, (Finset.univ.filter fun y => lp.compat0 x y = false).card ≤ el) ∧ el ≤ ℓ := by
  cases lp with
  | pair i κ =>
    exact ⟨κ.ell, by simp [LayoutProof.need, LayoutProof.sib], fun x => (hb.1 x).1,
      fun x => (hb.1 x).2, hb.2⟩
  | tree μ rnd ts _ _ _ _ _ _ =>
    have h : 0 < μ := hb.1
    obtain ⟨-, hbd, hell, -⟩ := hb.2 ⟨0, h⟩
    refine ⟨(ts.round ⟨0, h⟩).ell, by simp [LayoutProof.need, LayoutProof.sib, h],
      fun x => ?_, fun x => ?_, hell⟩
    · simp only [LayoutProof.compat0, h, dite_true]; exact (hbd x).1
    · simp only [LayoutProof.compat0, h, dite_true]; exact (hbd x).2

theorem LayoutProof.need_le_size {ℓ : ℕ} (lp : LayoutProof M Chal Out) (hb : lp.Bounded ℓ)
    (h1 : lp.OneRound) : (lp.need : ℝ≥0∞) ≤ ℓ * ((lp.size : ℝ≥0∞) - 1) := by
  cases lp with
  | pair i κ =>
    simp only [LayoutProof.need, LayoutProof.size]
    rw [show ((2 : ℕ) : ℝ≥0∞) - 1 = 1 by
      rw [show (1 : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) by simp, ← ENNReal.natCast_sub], mul_one]
    exact_mod_cast hb.2
  | tree μ rnd ts _ _ _ _ _ _ =>
    simp only [LayoutProof.OneRound] at h1
    subst h1
    have h : (0 : ℕ) < 1 := Nat.one_pos
    have e0 : (⟨0, h⟩ : Fin 1) = 0 := rfl
    obtain ⟨hk, -, hell, -⟩ := hb.2 0
    simp only [LayoutProof.need, LayoutProof.size, treeSize, h, dite_true, Fin.prod_univ_one,
      e0]
    rw [show ((ts.arity 0 : ℕ) : ℝ≥0∞) - 1 = ((ts.arity 0 - 1 : ℕ) : ℝ≥0∞) by
      rw [ENNReal.natCast_sub, Nat.cast_one], mul_comm (ℓ : ℝ≥0∞), Nat.cast_mul]
    gcongr

theorem LayoutProof.need_div_le_kappa {ℓ : ℕ} (lp : LayoutProof M Chal Out) (hb : lp.Bounded ℓ)
    (h1 : lp.OneRound) (N : ℕ) : (lp.need : ℝ≥0∞) / N ≤ lp.kappa N ∨ 1 ≤ lp.kappa N := by
  cases lp with
  | pair i κ => exact Or.inl le_rfl
  | tree μ rnd ts _ _ _ _ _ _ =>
    simp only [LayoutProof.OneRound] at h1
    subst h1
    have h : (0 : ℕ) < 1 := Nat.one_pos
    have e0 : (⟨0, h⟩ : Fin 1) = 0 := rfl
    obtain ⟨hk, -, -, -⟩ := hb.2 0
    simp only [LayoutProof.kappa, treeKappa, Fin.prod_univ_one, LayoutProof.need, h, dite_true,
      e0]
    have hX : ((ts.arity 0 : ℝ≥0∞) - 1) * ((ts.round 0).ell : ℝ≥0∞) =
        (((ts.arity 0 - 1) * (ts.round 0).ell : ℕ) : ℝ≥0∞) := by
      rw [Nat.cast_mul, ENNReal.natCast_sub, Nat.cast_one]
    rw [hX]
    set X : ℝ≥0∞ := (((ts.arity 0 - 1) * (ts.round 0).ell : ℕ) : ℝ≥0∞) / N
    by_cases hX1 : X ≤ 1
    · left
      rw [ENNReal.sub_sub_cancel one_ne_top hX1]
    · right
      rw [tsub_eq_zero_of_le (le_of_lt (not_le.mp hX1)), tsub_zero]

end Socket
