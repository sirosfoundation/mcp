-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Table.Run

/-!
# P1.4 Good values of a compatible round

For an accepted centre `c` and proof `i` at its base position `j`:
* `goodX_verB`: a value is good for the compatible round exactly when it is good for Theorem A's
  round (`Star.goodX`) and compatible with `c j`;
* `card_goodSet_le_countP_add`: the line's good set (`Star.goodSet`, with the original verifier)
  has at most `ℓ` more elements than the compatible round's good values in the pool, when at most
  `ℓ` answers are incompatible with `c j`, `c j` itself included;
* `card_goodSet_le_of_not_roundOk`: so a failing compatible round has a good set of at most `ℓ`
  values.
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P m' : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (acc : (Fin P → Chal) → α → Bool)
  (idx : Fin m' → α → Option (Fin P)) (ver : Fin m' → α → Chal → Bool)
  (compat : Fin m' → Chal → Chal → Bool)

omit [DecidableEq Chal] [Fintype Chal] in
theorem goodX_verB {c : Fin P → Chal} {i : Fin m'} {j : Fin P} (hj : idx i (T c) = some j)
    (x : Chal) :
    goodX T idx (verB idx ver compat c (T c)) i c j x =
      (goodX T idx ver i c j x && compat i (c j) x) := by
  unfold goodX witness verB
  rw [hj]
  by_cases h1 : idx i (T (Function.update c j x)) = some j <;>
    by_cases h2 : ver i (T (Function.update c j x)) x = true <;>
      by_cases h3 : compat i (c j) x = true <;> simp_all

/-- **The good set exceeds the compatible good values by at most `ℓ`.** -/
theorem card_goodSet_le_countP_add (ℓ : ℕ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {c : Fin P → Chal} (hacc : acc c (T c) = true) {i : Fin m'} {j : Fin P}
    (hj : idx i (T c) = some j) (hself : compat i (c j) (c j) = false)
    (hbad : (Finset.univ.filter fun x => compat i (c j) x = false).card ≤ ℓ) :
    (goodSet T idx ver i j c).card ≤
      (pool (c j)).countP (goodX T idx (verB idx ver compat c (T c)) i c j) + ℓ := by
  classical
  have hcj : c j ∈ goodSet T idx ver i j c := by
    simp [goodSet, goodX_centre T acc idx ver hT hacc hj]
  set A := (Finset.univ.erase (c j)).filter
    fun x => goodX T idx (verB idx ver compat c (T c)) i c j x = true
  set Bd := (Finset.univ.filter fun x => compat i (c j) x = false).erase (c j)
  have hA : (pool (c j)).countP (goodX T idx (verB idx ver compat c (T c)) i c j) = A.card :=
    countP_pool _ _
  have hsub : (goodSet T idx ver i j c).erase (c j) ⊆ A ∪ Bd := by
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨hne, hx⟩ := hx
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_union]
    by_cases hc : compat i (c j) x = true
    · left
      simp [A, hne, goodX_verB T idx ver compat hj, hx, hc]
    · right
      simp [Bd, hne, hc]
  have hBd : Bd.card + 1 ≤ ℓ := by
    have hmem : c j ∈ Finset.univ.filter fun x => compat i (c j) x = false := by simp [hself]
    have h := Finset.card_erase_add_one hmem
    change Bd.card + 1 = _ at h
    omega
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le A Bd
  have h3 := Finset.card_erase_add_one hcj
  omega

/-- A failing compatible round has a good set of at most `ℓ` values. -/
theorem card_goodSet_le_of_not_roundOk (ℓ : ℕ)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true)
    {c : Fin P → Chal} (hacc : acc c (T c) = true) {i : Fin m'} {j : Fin P}
    (hj : idx i (T c) = some j) (hself : compat i (c j) (c j) = false)
    (hbad : (Finset.univ.filter fun x => compat i (c j) x = false).card ≤ ℓ)
    (hok : roundOk T idx (verB idx ver compat c (T c)) c (T c) i = false) :
    (goodSet T idx ver i j c).card ≤ ℓ := by
  have h := card_goodSet_le_countP_add T acc idx ver compat ℓ hT hacc hj hself hbad
  simp only [roundOk, hj, decide_eq_false_iff_not, not_le, Nat.lt_one_iff] at hok
  omega

end Socket
