-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Count
import StarSharp.Statements
import Star.Table.Success

/-!
# S.5 (T′), success (P3)

`tableStar_success_sharp`: under `PosMult T idx d`, `Pr[acc] − d·P/N ≤ Pr[success]`.

As in `tableStar_success` (`Star/Table/Success.lean`), an accepted centre whose rounds do not all
succeed is charged to one failing proof `i` at its position `j` (`B i j c`); a failing round's
good set is the centre's own value (`goodSet_eq_singleton_of_not_roundOk`). The sum is regrouped
by position: per position `j`, the sum over the proofs of the failing weight is at most `d/N`
(`avg_fail_mult_le`), since on each fibre `{update c j x : x}` only the proofs that sit at `j` in
some `T (update c j x)` can fail, at most `d` of them (`PosMult`).
-/

open OracleComp OracleSpec ENNReal

namespace Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P m' : ℕ}
  {α : Type} (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)

/-- **(T′), success.** -/
theorem tableStar_success_sharp
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {d : ℕ} (hd : PosMult T idx d) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] - (d * P : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let r ← tableStar T acc idx ver}[r.1.isSome] := by
  classical
  rw [tsub_le_iff_right, prEvent_acc_eq, prEvent_tableStar_isSome]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  let B : Fin m' → Fin P → (Fin P → Chal) → Prop := fun i j c =>
    acc c (T c) = true ∧ idx i (T c) = some j ∧ roundOk T idx ver c (T c) i = false
  have hpt : ∀ c, w * (if acc c (T c) = true then 1 else 0) ≤
      w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true then 1 else 0) +
        ∑ j, w * ∑ i, (if B i j c then 1 else 0) := by
    intro c
    by_cases hacc : acc c (T c) = true
    · by_cases hall : ∀ i, roundOk T idx ver c (T c) i = true
      · simp [hacc, hall]
      · rw [not_forall] at hall
        obtain ⟨i, hi⟩ := hall
        obtain ⟨j, hj, -⟩ := hT c hacc i
        have hB : B i j c := ⟨hacc, hj, by simpa using hi⟩
        calc w * (if acc c (T c) = true then 1 else 0) = w * (if B i j c then 1 else 0) := by
              simp [hacc, hB]
          _ ≤ w * ∑ i, (if B i j c then 1 else 0) := by
              gcongr
              exact Finset.single_le_sum (f := fun i => if B i j c then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ i)
          _ ≤ ∑ j, w * ∑ i, (if B i j c then 1 else 0) :=
              Finset.single_le_sum (f := fun j => w * ∑ i, if B i j c then (1 : ℝ≥0∞) else 0)
                (fun _ _ => zero_le) (Finset.mem_univ j)
          _ ≤ _ := le_add_self
    · simp [hacc]
  have hfail : ∀ j, ∑ c, w * ∑ i, (if B i j c then 1 else 0) ≤
      (d : ℝ≥0∞) / Fintype.card Chal := fun j =>
    avg_fail_mult_le (fun i c => goodSet T idx ver i j c) j
      (fun i c y => goodSet_update T idx ver i j c y) d (fun i => B i j)
      (fun i c hc => goodSet_eq_singleton_of_not_roundOk T acc idx ver hT hc.1 hc.2.1 hc.2.2)
      (fun c => (Set.ncard_le_ncard fun i hi => by
        obtain ⟨x, hx⟩ := hi
        exact ⟨x, hx.2.1⟩).trans (hd j c))
  calc _ ≤ ∑ c, (w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ j, w * ∑ i, (if B i j c then 1 else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ j, ∑ c, w * ∑ i, (if B i j c then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin P → Chal))]
    _ ≤ ∑ c, w * (if acc c (T c) = true ∧ ∀ i, roundOk T idx ver c (T c) i = true
          then 1 else 0) + ∑ _j : Fin P, (d : ℝ≥0∞) / Fintype.card Chal :=
        add_le_add le_rfl (Finset.sum_le_sum fun j _ => hfail j)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc, mul_comm (P : ℝ≥0∞)]

end Star
