-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Collect

/-!
# P6.2 (XT′) A node of the tree extractor on a table: success

On a table `T` with VCV-io's counter:
* `treeNode_cons`, `run_look`, `run_nodeChild`: a node's unfolding; a child looks up its table,
  checks the round's position and builds its subtree;
* `NodeOK R₀ R c`: the node's success predicate, deterministic. A leaf is accepted (`leafOK`);
  a node for `ρ :: R` has its own subtree (`NodeOK R c`), the round's position `j`, and at least
  `need` values `x ≠ c j` of the line whose table keeps the round at `j` and has its subtree
  (`NodeOK R (update c j x)`);
* `node_isSome`: with the slot bounds (`RoundOK`), a node with `NodeOK` always succeeds: the
  `need` good values are collected (`collect_length`), distinct and different from `c j`
  (`collect_sound`), and the greedy selection keeps `sib` of them (`greedySel_length_eq`).
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {M : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- A child of a node: look up the table at `update c j x`, keep the round at `j`, build the
subtree there (`rec`). -/
def nodeChild (ρ : RoundData M Chal) (c : Fin P → Chal) (j : Fin P)
    (rec : (Fin P → Chal) → α → OracleComp (LookupSpec P Chal α) (Option (List ℕ → α)))
    (x : Chal) : OracleComp (LookupSpec P Chal α) (Option (Chal × (List ℕ → α))) := do
  let b' ← look (Function.update c j x)
  if idx ρ.entry b' = some j then Option.map (fun f => (x, f)) <$> rec (Function.update c j x) b'
  else pure none

theorem treeNode_cons (ρ : RoundData M Chal) (R : List (RoundData M Chal)) (c : Fin P → Chal)
    (b : α) : treeNode R₀ idx ver (ρ :: R) c b = (do
      let f0? ← treeNode R₀ idx ver R c b
      match f0?, idx ρ.entry b with
      | some f0, some j =>
          let kids ← collectChildren (lsample P Chal α)
            (nodeChild idx ρ c j (treeNode R₀ idx ver R)) ρ.need (pool (c j))
          let sel := greedySel ρ.compat (c j) ρ.sib [] kids
          pure (if sel.length = ρ.sib then some (graft f0 sel) else none)
      | _, _ => pure none) := by
  rw [treeNode]
  rfl

omit [DecidableEq Chal] [Fintype Chal] in
theorem run_look (c : Fin P → Chal) (s : ℕ) :
    (simulateQ (coins (S := ℕ) + counted T) (look (α := α) c)).run s = pure (T c, s + 1) := by
  simp only [look, QueryImpl.simulateQ_add_liftM_query_right, counted, StateT.run_bind,
    StateT.run_modify, StateT.run_pure, pure_bind]

omit [DecidableEq Chal] [Fintype Chal] in
theorem run_nodeChild (ρ : RoundData M Chal) (c : Fin P → Chal) (j : Fin P)
    (rec : (Fin P → Chal) → α → OracleComp (LookupSpec P Chal α) (Option (List ℕ → α)))
    (x : Chal) (s : ℕ) :
    (simulateQ (coins (S := ℕ) + counted T) (nodeChild idx ρ c j rec x)).run s =
      if idx ρ.entry (T (Function.update c j x)) = some j then
        (fun z => (z.1.map fun f => (x, f), z.2)) <$>
          (simulateQ (coins (S := ℕ) + counted T)
            (rec (Function.update c j x) (T (Function.update c j x)))).run (s + 1)
      else pure (none, s + 1) := by
  simp only [nodeChild, simulateQ_bind, StateT.run_bind, run_look, pure_bind]
  split_ifs <;> simp [simulateQ_map, StateT.run_map]

open Classical in
/-- **The success predicate of a node** (see the module docstring). -/
noncomputable def NodeOK : List (RoundData M Chal) → (Fin P → Chal) → Prop
  | [], c => leafOK R₀ idx ver c (T c) = true
  | ρ :: R, c => NodeOK R c ∧ ∃ j, idx ρ.entry (T c) = some j ∧
      ρ.need ≤ (pool (c j)).countP fun x => decide
        (idx ρ.entry (T (Function.update c j x)) = some j ∧ NodeOK R (Function.update c j x))

/-- The slot bounds of a round: `need = sib·ell`, every value incompatible with itself, at most
`ell` incompatible values per centre. -/
def RoundOK (ρ : RoundData M Chal) : Prop :=
  ∃ ell, ρ.need = ρ.sib * ell ∧ (∀ x, ρ.compat x x = false) ∧
    ∀ x, (Finset.univ.filter fun y => ρ.compat x y = false).card ≤ ell

/-- **A node with `NodeOK` always succeeds.** -/
theorem node_isSome : ∀ (R : List (RoundData M Chal)), (∀ ρ ∈ R, RoundOK ρ) →
    ∀ c, NodeOK T R₀ idx ver R c → ∀ s z,
      z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
        (treeNode R₀ idx ver R c (T c))).run s) → z.1.isSome
  | [], _, c, hok, s, z, hz => by
      simp only [NodeOK] at hok
      simp only [treeNode, hok, ite_true, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      rfl
  | ρ :: R, hR, c, hok, s, z, hz => by
      classical
      obtain ⟨hok0, j, hj, hneed⟩ := hok
      obtain ⟨ell, hne, hself, hcard⟩ := hR ρ List.mem_cons_self
      have hR' : ∀ ρ' ∈ R, RoundOK ρ' := fun ρ' h => hR ρ' (List.mem_cons_of_mem _ h)
      rw [treeNode_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨z0, hz0, hz⟩ := hz
      obtain ⟨f0, hf0⟩ := Option.isSome_iff_exists.mp
        (node_isSome R hR' c hok0 s z0 hz0)
      rcases z0 with ⟨f0?, s0⟩
      simp only at hf0
      subst hf0
      simp only [hj] at hz
      rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨z1, hz1, hz⟩ := hz
      simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
      subst hz
      -- the good values always give a child
      let G : Chal → Prop := fun x =>
        idx ρ.entry (T (Function.update c j x)) = some j ∧ NodeOK T R₀ idx ver R
          (Function.update c j x)
      have hG : ∀ x, G x → ∀ s z, z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
          (nodeChild idx ρ c j (treeNode R₀ idx ver R) x)).run s) → z.1.isSome := by
        intro x hx s z hz
        rw [run_nodeChild, ite_eq_left hx.1, support_map, Set.mem_image] at hz
        obtain ⟨y, hy, rfl⟩ := hz
        simpa using node_isSome R hR' _ hx.2 _ y hy
      have hlen := collect_length T _ G hG _ ρ.need (pool (c j)) rfl hneed s0 z1 hz1
      obtain ⟨hnd, hmem⟩ := collect_sound T _ (fun _ => True)
        (fun x s z hz w hw => by
          rw [run_nodeChild] at hz
          split_ifs at hz
          · rw [support_map, Set.mem_image] at hz
            obtain ⟨y, -, rfl⟩ := hz
            cases hy1 : y.1 with
            | none => simp [hy1] at hw
            | some f => simp [hy1] at hw; exact ⟨by rw [← hw], trivial⟩
          · simp at hz; subst hz; cases hw)
        _ ρ.need (pool (c j)) rfl (by simp [pool, Finset.nodup_toList]) s0 z1 hz1
      have hsel := greedySel_length_eq ρ.compat (c j) ρ.sib ell hself hcard z1.1 hnd
        (fun y hy => mem_pool.mp (hmem y hy).1) (by rw [hlen, hne])
      simp [hsel]

end Socket
