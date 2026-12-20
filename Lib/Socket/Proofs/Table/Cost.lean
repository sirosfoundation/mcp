-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Table.Success
import Socket.Statements.S2Pair
import Star.Table.Cost

/-!
# P1.6 (T′) with compatibility: cost, and the table lemma

* `expectedCalls_ccont_le`: after the centre, the rounds cost at most
  `1 + Σ_i N / ((|goodSet| − ℓ) + 1)` (the compatible good values in the pool are at least the good
  set minus `ℓ`, `card_goodSet_le_countP_add`).
* `compatTable_cost`: at most `1 + d·P·ℓ` look-ups in expectation (`avg_cost_mult_ell`).
* **`compatTableLemma`**: (T′), `compatTableStatement`.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
  (compat : Fin m' → Chal → Chal → Bool)

/-- The expected count after drawing the centre `c`. -/
theorem expectedCalls_ccont_le (ℓ : ℕ)
    (hc : ∀ i c, compat i c c = false ∧
      (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (c : Fin P → Chal) :
    expectedCalls (if acc c (T c) = true then
        (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
          (simulateQ (coins (S := ℕ) + counted T)
            (untilFail (roundAt idx (verB idx ver compat c (T c)) c (T c)))).run 1
      else pure (none, 1)) ≤
      1 + ∑ i, ∑ j, (if acc c (T c) = true ∧ idx i (T c) = some j then
        (Fintype.card Chal : ℝ≥0∞) / (((goodSet T idx ver i j c).card - ℓ : ℕ) + 1 : ℕ)
        else 0) := by
  by_cases hacc : acc c (T c) = true
  · simp only [hacc, ↓reduceIte]
    have hm := expectedCalls_map_output
      (fun y : Option (Fin m' → Chal × α) => y.map fun rs => (c, T c, rs))
      ((simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx (verB idx ver compat c (T c)) c (T c)))).run 1)
    beta_reduce at hm
    rw [hm, ← Nat.zero_add 1, counted_run_add T _ 0 1, expectedCalls_shift, add_comm]
    simp only [Nat.cast_one]
    refine add_le_add le_rfl ((expectedCalls_untilFail_le T _).trans
      (Finset.sum_le_sum fun i _ =>
        (expectedCalls_roundAt_le T idx (verB idx ver compat c (T c)) c (T c) i).trans ?_))
    cases hj : idx i (T c) with
    | none => simp
    | some j =>
      have hcount := card_goodSet_le_countP_add T acc idx ver compat ℓ hT hacc hj
        (hc i (c j)).1 (hc i (c j)).2
      rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [Ne.symm hj']) (by simp)]
      simp only [true_and, ↓reduceIte]
      refine ENNReal.div_le_div_left ?_ _
      have : (goodSet T idx ver i j c).card - ℓ ≤
          (pool (c j)).countP (goodX T idx (verB idx ver compat c (T c)) i c j) := by omega
      exact_mod_cast Nat.add_le_add_right this 1
  · simp [hacc]

/-- **(T′), cost.** -/
theorem compatTable_cost (ℓ : ℕ)
    (hc : ∀ i c, compat i c c = false ∧
      (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {d : ℕ} (hd : PosMult T idx d) :
    expRuns (compatTable T acc idx ver compat) ≤ 1 + d * P * ℓ := by
  classical
  rw [expRuns_eq_expectedCalls, compatTable]
  have hm := expectedCalls_map_output
    (fun y : Option ((Fin P → Chal) × α × (Fin m' → Chal × α)) =>
      y.map fun r => (r.1, fun i => (r.2.2 i).2))
    ((simulateQ (coins (S := ℕ) + counted T) (compatCore acc idx ver compat)).run 0)
  beta_reduce at hm
  rw [hm, run_compatCore]
  let : MeasurableSpace (Fin P → Chal) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin P → Chal, w * 1 = 1 := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  set f : Fin m' → Fin P → (Fin P → Chal) → ℝ≥0∞ := fun i j c =>
    if acc c (T c) = true ∧ idx i (T c) = some j then
      (Fintype.card Chal : ℝ≥0∞) / (((goodSet T idx ver i j c).card - ℓ : ℕ) + 1 : ℕ) else 0
  have hmain : ∀ j, ∑ c, w * ∑ i, f i j c ≤ d * ℓ := by
    intro j
    rcases Nat.eq_zero_or_pos ℓ with hℓ | hℓ
    · have hm0 : ∀ i : Fin m', False := fun i => by
        have h := hc i (Classical.arbitrary Chal)
        have hmem : Classical.arbitrary Chal ∈ Finset.univ.filter
            fun x => compat i (Classical.arbitrary Chal) x = false := by simp [h.1]
        have := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      have he : IsEmpty (Fin m') := ⟨hm0⟩
      simp
    · exact avg_cost_mult_ell (fun i c => goodSet T idx ver i j c) j
        (fun i c y => goodSet_update T idx ver i j c y) d ℓ hℓ
        (fun i c => acc c (T c) = true ∧ idx i (T c) = some j)
        (fun i c hc' => by simp [goodSet, goodX_centre T acc idx ver hT hc'.1 hc'.2])
        (fun c => (Set.ncard_le_ncard fun i hi => by
          obtain ⟨x, hx⟩ := hi
          exact ⟨x, hx.2⟩).trans (hd j c))
  calc _ ≤ ∑ c, (1 + ∑ i, ∑ j, f i j c) * w :=
        Finset.sum_le_sum fun c _ => by
          gcongr; exact expectedCalls_ccont_le T acc idx ver compat ℓ hc hT c
    _ = ∑ c, w * 1 + ∑ j, ∑ c, w * ∑ i, f i j c := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => by rw [one_mul, mul_one]
        · calc _ = ∑ c, ∑ j, ∑ i, f i j c * w :=
                Finset.sum_congr rfl fun c _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm (s := Finset.univ (α := Fin P → Chal))]
                exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
                  Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ ≤ 1 + ∑ _j : Fin P, (d * ℓ : ℝ≥0∞) := by
        rw [hw]
        exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => hmain j)
    _ = 1 + d * P * ℓ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- **(T′) The table lemma with compatibility and position multiplicity.** -/
theorem compatTableLemma : compatTableStatement (Chal := Chal) := by
  intro m' P d ℓ α T acc idx ver compat hc hT hd
  exact ⟨compatTable_success T acc idx ver compat ℓ hc hT hd,
    compatTable_cost T acc idx ver compat ℓ hc hT hd,
    fun _ _ _ h => compatTable_shape T acc idx ver compat h⟩

end Socket
