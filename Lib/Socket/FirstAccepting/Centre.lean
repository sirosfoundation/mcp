-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Frozen
import Socket.FirstAccepting.Sequence

/-! # The chance of losing a winning centre across its locally accepting rounds -/

open OracleComp OracleSpec ENNReal Rewinding
namespace Socket.FirstAccepting
open Star

variable {α Chal : Type} [Fintype Chal] [DecidableEq Chal] {n m : ℕ}
    (T : (Fin n → Chal) → α) (acc : (Fin n → Chal) → α → Bool)
    (idx : Fin m → α → Option (Fin n)) (ver : Fin m → α → Chal → Bool)
    (compat : Fin m → Chal → Chal → Bool)

omit [Fintype Chal] [DecidableEq Chal] in
private theorem keep_iff (c : Fin n → Chal) (rs : Fin m → Chal × α) :
    keep idx compat (c, T c, rs) = true ↔
      ∀ i, ∃ j, idx i (T c) = some j ∧ compat i (c j) (rs i).1 = true := by
  simp [keep, List.all_eq_true, Option.any_eq_true]

theorem centreFailure_le (ℓ : ℕ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    (c : Fin n → Chal) (ha : acc c (T c) = true)
    (hround : ∀ i j, idx i (T c) = some j → ∀ s,
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c (T c) i)).run s}[
        ¬ ∃ xa, z.1 = some xa ∧ compat i (c j) xa.1 = true] ≤
        (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card) :
    Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
        (untilFail (roundAt idx ver c (T c)))).run 1}[
      ¬ ∃ rs, z.1 = some rs ∧ keep idx compat (c, T c, rs) = true] ≤
      ∑ j, ∑ i, (if acc c (T c) = true ∧ idx i (T c) = some j then
        (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0) := by
  classical
  rw [Finset.sum_comm]
  let ok (i : Fin m) (xa : Chal × α) :=
    ∃ j, idx i (T c) = some j ∧ compat i (c j) xa.1 = true
  let loss (i : Fin m) := ∑ j, if acc c (T c) = true ∧ idx i (T c) = some j then
    (ℓ : ℝ≥0∞) / (goodSet T idx ver i j c).card else 0
  have oneRound (i : Fin m) (s : ℕ) :
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (roundAt idx ver c (T c) i)).run s}[
        ¬ ∃ xa, z.1 = some xa ∧ ok i xa] ≤ loss i := by
    obtain ⟨j, hj, _⟩ := hT c ha i
    refine (prEvent_mono _ _ _ (fun z hz h => ?_)).trans ((hround i j hj s).trans ?_)
    · obtain ⟨xa, hx, hc⟩ := h
      exact hz ⟨xa, hx, j, hj, hc⟩
    · simp [loss, ha, hj]
  refine (prEvent_mono _ _ _ ?_).trans
    (sequenceFailure_le T (roundAt idx ver c (T c)) ok loss oneRound 1)
  rintro z h ⟨rs, hrs, hok⟩
  exact h ⟨rs, hrs, (keep_iff T idx compat c rs).2 hok⟩

end Socket.FirstAccepting
