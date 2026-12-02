-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Centre
import Socket.FirstAccepting.Position
import Socket.FirstAccepting.Round

/-! # Averaging the first-accepting success bound over the original centre -/

open OracleComp OracleSpec ENNReal Rewinding
open scoped Classical
namespace Socket.FirstAccepting
open Star

variable {α Chal : Type} [Fintype Chal] [DecidableEq Chal] [SampleableType Chal] {n m : ℕ}
    (T : (Fin n → Chal) → α) (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
    (compat : Fin m → Chal → Chal → Bool) (W : α → Prop)

private noncomputable def hit (c : Fin n → Chal) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
    (untilFail (roundAt idx ver c (T c)))).run 1}[
      ∃ rs, z.1 = some rs ∧ keep idx compat (c, T c, rs) = true]

private theorem tableWin_eq :
    Pr{let z ← table T acc idx ver compat}[∃ r, z.1 = some r ∧ W r.2.1] =
      ∑ c, (Fintype.card (Fin n → Chal) : ℝ≥0∞)⁻¹ *
        (if acc c (T c) = true ∧ W (T c) then hit T idx ver compat c else 0) := by
  classical
  simp only [table, core, simulateQ_map, StateT.run_map, Functor.map_map, run_starCore,
    prEvent_bind_eq_sum_fintype, SampleableType.prEvent_uniformSample_eq_singleton]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  by_cases ha : acc c (T c) = true
  · simp only [ha, ↓reduceIte, true_and, Functor.map_map]
    by_cases hw : W (T c)
    · rw [ite_eq_left hw]
      unfold hit
      refine prEvent_congr_of_support _ _ _ fun z _ => ?_
      rcases z with ⟨o,k⟩
      cases o with
      | none => simp
      | some rs =>
        by_cases hk : keep idx compat (c, T c, rs) = true <;> simp [hk, hw]
    · rw [ite_eq_right hw]
      trans Pr{let _z ← (simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx ver c (T c)))).run 1}[False]
      · refine prEvent_congr_of_support _ _ _ fun z _ => ?_
        rcases z with ⟨_ | rs,k⟩
        · simp
        · simp [hw]
      · simp
  · simp [ha, prEvent_pure_prop]

/-- Integrate local losses at their original positions. W scores the original presentation. -/
theorem tableSuccess_of_round (d ℓ : ℕ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (hd : PosMult T idx d)
    (hr : ∀ c, acc c (T c) = true → ∀ i j, idx i (T c) = some j → ∀ s,
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c (T c) i)).run s}[
        ¬ ∃ xa, z.1 = some xa ∧ compat i (c j) xa.1 = true] ≤
        (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card) :
    Pr{let c ← $ᵗ (Fin n → Chal)}[acc c (T c) = true ∧ W (T c)] -
      (d * n * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← table T acc idx ver compat}[∃ r, z.1 = some r ∧ W r.2.1] := by
  classical
  let w := (Fintype.card (Fin n → Chal) : ℝ≥0∞)⁻¹
  let win (c : Fin n → Chal) := acc c (T c) = true ∧ W (T c)
  let charge c j := ∑ i, if acc c (T c) = true ∧ idx i (T c) = some j then
    (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0
  have base : Pr{let c ← $ᵗ (Fin n → Chal)}[win c] =
      ∑ c, w * (if win c then 1 else 0) := by
    simpa [win, w] using (prEvent_acc_eq T (fun c a => decide (acc c a = true ∧ W a)))
  have point (c : Fin n → Chal) :
      w * (if win c then 1 else 0) ≤
        w * (if win c then hit T idx ver compat c else 0) + ∑ j, w * charge c j := by
    by_cases hw : win c
    · simp only [hw, ↓reduceIte]
      rw [← Finset.mul_sum, ← mul_add]
      apply mul_le_mul_right
      have hh := centreFailure_le T acc idx ver compat ℓ hT c hw.1 (hr c hw.1)
      rw [prEvent_not_eq_one_sub] at hh
      exact tsub_le_iff_right.mp hh |>.trans_eq (add_comm _ _)
    · simp [hw]
  rw [tsub_le_iff_right, tableWin_eq]
  change Pr{let c ← $ᵗ (Fin n → Chal)}[win c] ≤
    ∑ c, w * (if win c then hit T idx ver compat c else 0) + _
  rw [base]
  refine (Finset.sum_le_sum fun c _ => point c).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ (α := Fin n → Chal))]
  refine add_le_add le_rfl ?_
  calc _ ≤ ∑ _j : Fin n, (d * ℓ : ℝ≥0∞) / Fintype.card Chal :=
        Finset.sum_le_sum fun j _ => positionLoss_le T acc idx ver d ℓ j hT hd
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_div_assoc]
        simp only [mul_assoc, mul_comm]

/-- The probability loss on any deterministic replay table, for the explicit extractor. -/
theorem tableSuccess (d ℓ : ℕ)
    (hc : ∀ i c, compat i c c = false ∧ (Finset.univ.filter fun x => compat i c x = false).card ≤ ℓ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (hd : PosMult T idx d) :
    Pr{let c ← $ᵗ (Fin n → Chal)}[acc c (T c) = true ∧ W (T c)] -
      (d * n * ℓ : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← table T acc idx ver compat}[∃ r, z.1 = some r ∧ W r.2.1] :=
  tableSuccess_of_round T acc idx ver compat W d ℓ hT hd fun c ha i j hj =>
    roundFailure_le T acc idx ver compat hT ha hj (hc i (c j))

end Socket.FirstAccepting
