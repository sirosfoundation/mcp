-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.Table.Until
import Star.Table.Count
import Star.Extractor

/-!
# 3.5 The star algorithm on a table, step by step

* `expRuns_eq_expectedCalls`: our expected count `expRuns` is VCV-io's `expectedCalls`.
* `run_starCore`: on a table, `starCore` draws the centre `c`, looks up `T c` (one count), and if
  `acc c (T c)` runs the rounds from counter `1`.
* Proof `i`'s round (`roundAt`) at its base position: sound, succeeding exactly when the pool
  holds a good value, and with expected count at most `N / |goodSet|`.
* `goodSet i j c`: the good values of position `j` for proof `i`; it depends only on `c` off `j`,
  and contains `c j` for an accepted centre.
-/

open OracleComp OracleSpec Rewinding ENNReal MeasureTheory

namespace Star

/-- `expRuns` is VCV-io's expected counter `expectedCalls`. -/
theorem expRuns_eq_expectedCalls {β : Type} (mx : ProbComp (β × ℕ)) :
    expRuns mx = expectedCalls mx := by
  rw [expRuns, expectedCalls_eq_lintegral_counter, lintegral_countable']
  refine tsum_congr fun n => ?_
  rw [prEvent_eq_evalDist_singleton, mul_comm]

theorem coins_run {β : Type} (oa : ProbComp β) (s : ℕ) :
    (simulateQ (coins (S := ℕ)) oa).run s = (·, s) <$> oa := by
  simp [coins, simulateQ_liftTarget]

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

/-- **The star algorithm on a table.** -/
theorem run_starCore [SampleableType Chal] :
    (simulateQ (coins (S := ℕ) + counted T) (starCore acc idx ver)).run 0 =
      ($ᵗ (Fin P → Chal) : ProbComp (Fin P → Chal)) >>= fun c =>
        if acc c (T c) = true then
          (fun z => (z.1.map fun rs => (c, T c, rs), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T) (untilFail (roundAt idx ver c (T c)))).run 1
        else pure (none, 1) := by
  simp only [starCore, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split_ifs <;> simp [simulateQ_map, StateT.run_map]

/-- Whether proof `i`'s round succeeds around the centre `c` with base output `b`. -/
noncomputable def roundOk (c : Fin P → Chal) (b : α) (i : Fin m') : Bool :=
  match idx i b with
  | some j => decide (1 ≤ (pool (c j)).countP (goodX T idx ver i c j))
  | none => false

theorem roundAt_isSome (c : Fin P → Chal) (b : α) (i : Fin m') (s : ℕ)
    {z : Option (Chal × α) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c b i)).run s)) :
    z.1.isSome = roundOk T idx ver c b i := by
  unfold roundAt at hz
  unfold roundOk
  cases h : idx i b with
  | none =>
      simp only [h, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]; rfl
  | some j =>
      simp only [h] at hz
      exact poolRound_isSome T idx ver i c j hz

theorem roundAt_sound (c : Fin P → Chal) (b : α) (i : Fin m') (s : ℕ)
    {z : Option (Chal × α) × ℕ}
    (hz : z ∈ support ((simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c b i)).run s))
    {x : Chal} {a : α} (hxa : z.1 = some (x, a)) :
    ∃ j, idx i b = some j ∧ x ≠ c j ∧ a = T (Function.update c j x) ∧ idx i a = some j ∧
      ver i a x = true := by
  unfold roundAt at hz
  cases h : idx i b with
  | none =>
      simp only [h, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      rw [hz] at hxa; cases hxa
  | some j =>
      simp only [h] at hz
      exact ⟨j, rfl, poolRound_sound T idx ver i c j hz hxa⟩

/-- The good values of position `j` for proof `i` around `c`. -/
def goodSet (i : Fin m') (j : Fin P) (c : Fin P → Chal) : Finset Chal :=
  Finset.univ.filter fun x => goodX T idx ver i c j x = true

omit [DecidableEq Chal] in
theorem goodSet_update (i : Fin m') (j : Fin P) (c : Fin P → Chal) (y : Chal) :
    goodSet T idx ver i j (Function.update c j y) = goodSet T idx ver i j c := by
  simp [goodSet, goodX, witness, Function.update_idem]

/-- The pool's good values and the centre's own value make up the good set. -/
theorem countP_pool_add_one (i : Fin m') (j : Fin P) (c : Fin P → Chal)
    (hc : goodX T idx ver i c j (c j) = true) :
    (pool (c j)).countP (goodX T idx ver i c j) + 1 = (goodSet T idx ver i j c).card := by
  have hmem : c j ∈ Finset.univ.filter fun x => goodX T idx ver i c j x = true := by simp [hc]
  rw [countP_pool, Finset.filter_erase, Finset.card_erase_of_mem hmem, goodSet]
  have := Finset.card_pos.mpr ⟨_, hmem⟩
  omega

omit [DecidableEq Chal] [Fintype Chal] in
/-- For an accepted centre, the centre's own value is good at proof `i`'s position. -/
theorem goodX_centre (hT : ∀ c, acc c (T c) = true →
      ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {c : Fin P → Chal} (hacc : acc c (T c) = true) {i : Fin m'} {j : Fin P}
    (hj : idx i (T c) = some j) : goodX T idx ver i c j (c j) = true := by
  obtain ⟨j', hj', hv⟩ := hT c hacc i
  rw [hj] at hj'
  cases hj'
  simp [goodX, witness, Function.update_eq_self, hj, hv]

theorem expectedCalls_roundAt_le (c : Fin P → Chal) (b : α) (i : Fin m') :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c b i)).run 0) ≤
      match idx i b with
      | some j => (Fintype.card Chal : ℝ≥0∞) / ((pool (c j)).countP (goodX T idx ver i c j) + 1)
      | none => 0 := by
  unfold roundAt
  cases h : idx i b with
  | none => simp
  | some j => exact expectedCalls_poolRound_le T idx ver i c j

end Star
