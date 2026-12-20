-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Core

/-!
# P4.5 (XT₁) The tree algorithm on a table: success

**`treeTable_success`**: `Pr_c[acc] − P·Σ_t need_t/N ≤ Pr[the tree algorithm returns]`. A proof's
round fails only when the pool holds fewer than `need_t` good values (`troundAt_isSome_of_le`),
that is when the line's good set (Theorem A's `goodSet`, the centre's value included) has at most
`need_t` values; per position the failing weight is at most `need_t/N` (`avg_fail_mult_ell` with
one proof).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq Chal] [Fintype Chal] [SampleableType Chal] {P n : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (lay : Fin n → LayoutProof M Chal Out)
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- The failure event of proof `t` at position `j`. -/
def failAt (e : Fin n → Fin M) (t : Fin n) (j : Fin P) (c : Fin P → Chal) : Prop :=
  acc c (T c) = true ∧ idx (e t) (T c) = some j ∧
    (pool (c j)).countP (goodX T idx ver (e t) c j) < (lay t).need

/-- **The success of the tree algorithm on a table.** -/
theorem treeTable_success (e : Fin n → Fin M) (he : ∀ t, (lay t).entry? = some (e t))
    (ell : Fin n → ℕ) (hneed : ∀ t, (lay t).need = (lay t).sib * ell t)
    (hself : ∀ t x, (lay t).compat0 x x = false)
    (hcard : ∀ t x, (Finset.univ.filter fun y => (lay t).compat0 x y = false).card ≤ ell t)
    (hT : ∀ c, acc c (T c) = true → ∀ i, ∃ j, idx i (T c) = some j ∧ ver i (T c) (c j) = true) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        (P * ∑ t, (lay t).need : ℝ≥0∞) / Fintype.card Chal ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0}[
        z.1.isSome] := by
  classical
  have hne : Nonempty Chal := ⟨(SampleableType.selectElem : ProbComp Chal).defaultResult⟩
  rw [tsub_le_iff_right, prEvent_acc_eq]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  -- the success probability is at least the weight of the centres where no round fails
  have hsucc : ∑ c, w * (if acc c (T c) = true ∧ ∀ t j, ¬ failAt T lay acc idx ver e t j c
      then 1 else 0) ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0}[
        z.1.isSome] := by
    rw [run_treeCore, prEvent_bind_eq_sum_fintype]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    gcongr
    by_cases hok : acc c (T c) = true ∧ ∀ t j, ¬ failAt T lay acc idx ver e t j c
    · rw [ite_eq_left hok, ite_eq_left hok.1]
      refine le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_).symm
      rw [support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only [Option.isSome_map]
      refine untilFail_isSome_of T _ (fun t s z hz => ?_) 1 y hy
      obtain ⟨j, hj, -⟩ := hT c hok.1 (e t)
      have hle : (lay t).need ≤ (pool (c j)).countP (goodX T idx ver (e t) c j) := by
        by_contra hlt
        exact hok.2 t j ⟨hok.1, hj, by omega⟩
      exact troundAt_isSome_of_le T idx ver (lay t) c (T c) (e t) j (he t) hj (ell t) (hneed t)
        (hself t) (hcard t) hle hz
    · rw [ite_eq_right hok]
      exact zero_le
  -- the failure weight of proof `t` at position `j`
  have hfail : ∀ t j, ∑ c, w * (if failAt T lay acc idx ver e t j c then 1 else 0) ≤
      ((lay t).need : ℝ≥0∞) / Fintype.card Chal := by
    intro t j
    have h := avg_fail_mult_ell (m' := 1) (fun _ c => goodSet T idx ver (e t) j c) j
      (fun _ c y => goodSet_update T idx ver (e t) j c y) 1 (lay t).need
      (fun _ c => failAt T lay acc idx ver e t j c)
      (fun _ c hB => by
        obtain ⟨hacc, hj, hlt⟩ := hB
        have hcj := goodX_centre T acc idx ver hT hacc hj
        refine ⟨by simp [goodSet, hcj], ?_⟩
        have := countP_pool_add_one T idx ver (e t) j c hcj
        omega)
      (fun c => (Set.ncard_le_card _).trans (by simp))
    simpa only [Fin.sum_univ_one, one_mul, Nat.cast_one] using h
  have hpt : ∀ c, w * (if acc c (T c) = true then 1 else 0) ≤
      w * (if acc c (T c) = true ∧ ∀ t j, ¬ failAt T lay acc idx ver e t j c then 1 else 0) +
        ∑ t, ∑ j, w * (if failAt T lay acc idx ver e t j c then 1 else 0) := by
    intro c
    by_cases hacc : acc c (T c) = true
    · by_cases hall : ∀ t j, ¬ failAt T lay acc idx ver e t j c
      · simp [hacc, hall]
      · push Not at hall
        obtain ⟨t, j, hB⟩ := hall
        calc w * (if acc c (T c) = true then 1 else 0) =
              w * (if failAt T lay acc idx ver e t j c then 1 else 0) := by simp [hacc, hB]
          _ ≤ ∑ j, w * (if failAt T lay acc idx ver e t j c then 1 else 0) :=
              Finset.single_le_sum (f := fun j => w * (if failAt T lay acc idx ver e t j c
                then (1 : ℝ≥0∞) else 0)) (fun _ _ => zero_le) (Finset.mem_univ j)
          _ ≤ ∑ t, ∑ j, w * (if failAt T lay acc idx ver e t j c then 1 else 0) :=
              Finset.single_le_sum (f := fun t => ∑ j, w * (if failAt T lay acc idx ver e t j c
                then (1 : ℝ≥0∞) else 0)) (fun _ _ => zero_le) (Finset.mem_univ t)
          _ ≤ _ := le_add_self
    · simp [hacc]
  calc _ ≤ ∑ c, (w * (if acc c (T c) = true ∧ ∀ t j, ¬ failAt T lay acc idx ver e t j c
          then 1 else 0) + ∑ t, ∑ j, w * (if failAt T lay acc idx ver e t j c then 1 else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, w * (if acc c (T c) = true ∧ ∀ t j, ¬ failAt T lay acc idx ver e t j c
          then 1 else 0) +
          ∑ t, ∑ j, ∑ c, w * (if failAt T lay acc idx ver e t j c then 1 else 0) := by
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ => Finset.sum_comm
    _ ≤ Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCore lay acc idx ver)).run 0}[
          z.1.isSome] + ∑ t, ∑ _j : Fin P, ((lay t).need : ℝ≥0∞) / Fintype.card Chal :=
        add_le_add hsucc (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun j _ => hfail t j)
    _ = _ := by
        congr 1
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.mul_sum, Nat.cast_sum, div_eq_mul_inv, mul_assoc, Finset.sum_mul]
        simp only [div_eq_mul_inv]

end Socket
