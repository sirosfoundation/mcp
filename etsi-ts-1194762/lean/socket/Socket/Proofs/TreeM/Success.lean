-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Telescope

/-!
# P6.8 (XT′) The tree algorithm on a table: success

* `run_treeCoreM`: the centre, then, if accepted, every proof's root node in order;
* **`treeTableM_success`**: `Pr_c[acc] − Σ_t (1 − Π_ρ (1 − δ_ρ))·P ≤ Pr[the algorithm returns]`,
  with the products over each proof's rounds. On a centre where every proof's root node has
  `NodeOK`, every root node succeeds (`node_isSome`); the accepted centres where proof `t`'s root
  node has no `NodeOK` weigh at most `(1 − Π_ρ (1 − δ_ρ))·P` (`fail_le`).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]
  {P n : ℕ} {α : Type} (T : (Fin P → Chal) → α) (rs : Fin n → List (RoundData M Chal))
  (acc : (Fin P → Chal) → α → Bool) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- **The tree algorithm on a table.** -/
theorem run_treeCoreM :
    (simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0 =
      ($ᵗ (Fin P → Chal) : ProbComp (Fin P → Chal)) >>= fun c =>
        if acc c (T c) = true then
          (fun z => (z.1.map fun fs => (c, T c, fs), z.2)) <$>
            (simulateQ (coins (S := ℕ) + counted T)
              (untilFail fun t => treeNode (rs t) idx ver (rs t) c (T c))).run 1
        else pure (none, 1) := by
  simp only [treeCoreM, simulateQ_bind, StateT.run_bind, QueryImpl.simulateQ_add_liftComp_left,
    coins_run, bind_map_left]
  refine bind_congr fun c => ?_
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]
  split_ifs <;> simp [simulateQ_map, StateT.run_map]

open Classical in
/-- **The success of the tree algorithm on a table.** -/
theorem treeTableM_success (hround : ∀ t, ∀ ρ ∈ rs t, RoundOK ρ)
    (hleaf : ∀ c, acc c (T c) = true → ∀ t, leafOK (rs t) idx ver c (T c) = true) :
    Pr{let c ← $ᵗ (Fin P → Chal)}[acc c (T c) = true] -
        ∑ t, (1 - ((rs t).map fun ρ => 1 - roundDelta (Chal := Chal) ρ).prod) * P ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0}[
        z.1.isSome] := by
  have hne : Nonempty Chal := ⟨(SampleableType.selectElem : ProbComp Chal).defaultResult⟩
  rw [tsub_le_iff_right, prEvent_acc_eq]
  set w := (Fintype.card (Fin P → Chal) : ℝ≥0∞)⁻¹
  set ok : Fin n → (Fin P → Chal) → Prop := fun t c => NodeOK T (rs t) idx ver (rs t) c
  have hsucc : ∑ c, w * (if acc c (T c) = true ∧ ∀ t, ok t c then 1 else 0) ≤
      Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (treeCoreM rs acc idx ver)).run 0}[
        z.1.isSome] := by
    rw [run_treeCoreM, prEvent_bind_eq_sum_fintype]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    gcongr
    by_cases hok : acc c (T c) = true ∧ ∀ t, ok t c
    · rw [ite_eq_left hok, ite_eq_left hok.1]
      refine le_of_eq (prEvent_eq_one_of_forall_mem_support _ _ fun z hz => ?_).symm
      rw [support_map, Set.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      simp only [Option.isSome_map]
      exact untilFail_isSome_of T _ (fun t s z hz =>
        node_isSome T (rs t) idx ver (rs t) (hround t) c (hok.2 t) s z hz) 1 y hy
    · rw [ite_eq_right hok]
      exact zero_le
  have hfail : ∀ t, ∑ c, w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0) ≤
      (1 - ((rs t).map fun ρ => 1 - roundDelta (Chal := Chal) ρ).prod) * P := fun t => by
    convert fail_le T (rs t) idx ver (fun c => acc c (T c) = true) fun c h => hleaf c h t
  have hpt : ∀ c, w * (if acc c (T c) = true then 1 else 0) ≤
      w * (if acc c (T c) = true ∧ ∀ t, ok t c then 1 else 0) +
        ∑ t, w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0) := by
    intro c
    by_cases hacc : acc c (T c) = true
    · by_cases hall : ∀ t, ok t c
      · simp [hacc, hall]
      · push Not at hall
        obtain ⟨t, ht⟩ := hall
        calc w * (if acc c (T c) = true then 1 else 0) =
              w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0) := by simp [hacc, ht]
          _ ≤ ∑ t, w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0) :=
              Finset.single_le_sum (f := fun t => w * (if acc c (T c) = true ∧ ¬ ok t c
                then (1 : ℝ≥0∞) else 0)) (fun _ _ => zero_le) (Finset.mem_univ t)
          _ ≤ _ := le_add_self
    · simp [hacc]
  calc _ ≤ ∑ c, (w * (if acc c (T c) = true ∧ ∀ t, ok t c then 1 else 0) +
          ∑ t, w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0)) :=
        Finset.sum_le_sum fun c _ => hpt c
    _ = ∑ c, w * (if acc c (T c) = true ∧ ∀ t, ok t c then 1 else 0) +
          ∑ t, ∑ c, w * (if acc c (T c) = true ∧ ¬ ok t c then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ _ := add_le_add hsucc (Finset.sum_le_sum fun t _ => hfail t)

end Socket
