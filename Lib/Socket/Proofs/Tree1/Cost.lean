-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Success

/-!
# P4.6 (XT₁) The tree algorithm on a table: cost

**`treeTable_cost`**: at most `1 + P·Σ_t need_t` look-ups in expectation. After the centre, proof
`t`'s round draws at most `need_t · N / |G|` values in expectation, `G` the line's good set with
the centre's value (`expectedCalls_troundAt_le`, `countP_pool_add_one`); per position these
weights add up to at most `need_t` (`avg_cost_mult_ell` with one proof and `ℓ = 1`).
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P n : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (lay : Fin n → LayoutProof M Chal Out)
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- The cost weight of proof `t` at position `j` around `c`. -/
noncomputable def costW (e : Fin n → Fin M) (t : Fin n) (j : Fin P) (c : Fin P → Chal) : ℝ≥0∞ :=
  if acc c (T c) = true ∧ idx (e t) (T c) = some j then
    (Fintype.card Chal : ℝ≥0∞) / (((goodSet T idx ver (e t) j c).card - 1 : ℕ) + 1 : ℕ)
  else 0

omit [SampleableType Chal] in
/-- The expected count after drawing the centre `c`. -/
theorem expectedCalls_tcont_le (e : Fin n → Fin M) (he : ∀ t, (lay t).entry? = some (e t))
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (c : Fin P → Chal) :
    expectedCalls (if acc c (T c) = true then
        (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
          (simulateQ (coins (S := ℕ) + counted T)
            (untilFail fun t => troundAt idx ver c (T c) (lay t))).run 1
      else pure (none, 1)) ≤
      1 + ∑ t, ∑ j, ((lay t).need : ℝ≥0∞) * costW T acc idx ver e t j c := by
  by_cases hacc : acc c (T c) = true
  · rw [ite_eq_left hacc]
    have hm := expectedCalls_map_output
      (fun y : Option (Fin n → List (Chal × α)) => y.map fun rs => (c, T c, rs))
      ((simulateQ (coins (S := ℕ) + counted T)
        (untilFail fun t => troundAt idx ver c (T c) (lay t))).run 1)
    beta_reduce at hm
    rw [hm, ← Nat.zero_add 1, counted_run_add T _ 0 1, expectedCalls_shift, add_comm]
    simp only [Nat.cast_one]
    refine add_le_add le_rfl ((expectedCalls_untilFail_le T _).trans
      (Finset.sum_le_sum fun t _ => ?_))
    obtain ⟨j, hj, -⟩ := hT c hacc (e t)
    have hcj := goodX_centre T acc idx ver hT hacc hj
    refine (expectedCalls_troundAt_le T idx ver (lay t) c (T c) (e t) j (he t) hj).trans ?_
    rw [Finset.sum_eq_single j (fun j' _ hj' => by simp [costW, hj, Ne.symm hj']) (by simp)]
    simp only [costW, hacc, hj, and_self, ↓reduceIte]
    rw [mul_div_assoc]
    gcongr
    have := countP_pool_add_one T idx ver (e t) j c hcj
    refine le_of_eq ?_
    push_cast
    rw [← this]
    simp
  · rw [ite_eq_right hacc]
    simp

/-- **The cost of the tree algorithm on a table.** -/
theorem treeTable_cost (e : Fin n → Fin M) (he : ∀ t, (lay t).entry? = some (e t))
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0) ≤
      1 + (P * ∑ t, (lay t).need : ℝ≥0∞) := by
  classical
  have hne : Nonempty Chal := ⟨(SampleableType.selectElem : ProbComp Chal).defaultResult⟩
  rw [run_treeCore]
  let : MeasurableSpace (Fin P → Chal) := ⊤
  rw [expectedCalls_bind, lintegral_fintype]
  simp only [SampleableType.evalDist_uniformSample_singleton]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  have hw : ∑ _c : Fin P → Chal, w * 1 = 1 := by
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, w]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  have hmain : ∀ t j, ∑ c, w * (((lay t).need : ℝ≥0∞) * costW T acc idx ver e t j c) ≤
      (lay t).need := by
    intro t j
    have h := avg_cost_mult_ell (m' := 1) (fun _ c => goodSet T idx ver (e t) j c) j
      (fun _ c y => goodSet_update T idx ver (e t) j c y) 1 1 le_rfl
      (fun _ c => acc c (T c) = true ∧ idx (e t) (T c) = some j)
      (fun _ c hc' => by simp [goodSet, goodX_centre T acc idx ver hT hc'.1 hc'.2])
      (fun c => (Set.ncard_le_card _).trans (by simp))
    simp only [Fin.sum_univ_one, Nat.cast_one, mul_one] at h
    calc _ = ((lay t).need : ℝ≥0∞) * ∑ c, w * costW T acc idx ver e t j c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (lay t).need * 1 := by
          gcongr
          simpa only [costW] using h
      _ = _ := mul_one _
  calc _ ≤ ∑ c, (1 + ∑ t, ∑ j, ((lay t).need : ℝ≥0∞) * costW T acc idx ver e t j c) * w :=
        Finset.sum_le_sum fun c _ => by
          gcongr; exact expectedCalls_tcont_le T lay acc idx ver e he hT c
    _ = ∑ c, w * 1 + ∑ t, ∑ j, ∑ c, w * (((lay t).need : ℝ≥0∞) * costW T acc idx ver e t j c) := by
        simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun c _ => by rw [one_mul, mul_one]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => mul_comm _ _
    _ ≤ 1 + ∑ t, ∑ _j : Fin P, ((lay t).need : ℝ≥0∞) := by
        rw [hw]
        exact add_le_add le_rfl (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ =>
          hmain t j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Nat.cast_sum]

end Socket
