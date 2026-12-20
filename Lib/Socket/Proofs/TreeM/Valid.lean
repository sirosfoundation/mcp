-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Node

/-!
# P6.3 (XT′) A node of the tree extractor on a table: its outputs

`NodeValid R₀ R c f`: the facts of a node's output `f` at table `c`. A leaf's output is `T c` on
every path, accepted (`leafOK`); a node for `ρ :: R` has the round's position `j`, its own subtree
`f0` (`NodeValid R c f0`) and `sib` selected siblings `(x, f')`, `f = graft f0 sel`: each `x ≠ c j`
compatible with `c j`, the round still at `j` in `T (update c j x)`, `NodeValid R (update c j x) f'`;
the selected values pairwise compatible.

* `node_valid`: every output of a node has these facts (`collect_sound`, `greedySel_valid`);
* `NodeValid.leafOK`: a node's own table is accepted (its leaf along child `0`).
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {M : ℕ} {Chal : Type} [DecidableEq Chal] [Fintype Chal] {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- **The facts of a node's output** (see the module docstring). -/
def NodeValid : List (RoundData M Chal) → (Fin P → Chal) → (List ℕ → α) → Prop
  | [], c, f => (∀ p, f p = T c) ∧ leafOK R₀ idx ver c (T c) = true
  | ρ :: R, c, f => ∃ j, idx ρ.entry (T c) = some j ∧ ∃ f0 sel, f = graft f0 sel ∧
      NodeValid R c f0 ∧ sel.length = ρ.sib ∧
      (∀ y ∈ sel, y.1 ≠ c j ∧ ρ.compat (c j) y.1 = true ∧
        idx ρ.entry (T (Function.update c j y.1)) = some j ∧
        NodeValid R (Function.update c j y.1) y.2) ∧
      sel.Pairwise fun z y => ρ.compat z.1 y.1 = true

omit [DecidableEq Chal] [Fintype Chal] in
/-- A node's own table is accepted. -/
theorem NodeValid.leafOK : ∀ {R : List (RoundData M Chal)} {c : Fin P → Chal}
    {f : List ℕ → α}, NodeValid T R₀ idx ver R c f → leafOK R₀ idx ver c (T c) = true
  | [], _, _, h => h.2
  | _ :: _, _, _, h => by
      obtain ⟨-, -, f0, -, -, h0, -⟩ := h
      exact NodeValid.leafOK h0

/-- **Every output of a node has the facts of `NodeValid`.** -/
theorem node_valid : ∀ (R : List (RoundData M Chal)) (c : Fin P → Chal) (s : ℕ) z,
    z ∈ support ((simulateQ (coins (S := ℕ) + counted T)
      (treeNode R₀ idx ver R c (T c))).run s) → ∀ f, z.1 = some f → NodeValid T R₀ idx ver R c f
  | [], c, s, z, hz, f, hf => by
      simp only [treeNode, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst hz
      split_ifs at hf with hok
      cases hf
      exact ⟨fun _ => rfl, hok⟩
  | ρ :: R, c, s, z, hz, f, hf => by
      classical
      rw [treeNode_cons, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
      obtain ⟨⟨f0?, s0⟩, hz0, hz⟩ := hz
      cases f0? with
      | none => simp only [simulateQ_pure, StateT.run_pure, support_pure,
          Set.mem_singleton_iff] at hz; subst hz; cases hf
      | some f0 =>
        cases hj : idx ρ.entry (T c) with
        | none => simp only [hj, simulateQ_pure, StateT.run_pure, support_pure,
            Set.mem_singleton_iff] at hz; subst hz; cases hf
        | some j =>
          simp only [hj] at hz
          rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
          obtain ⟨z1, hz1, hz⟩ := hz
          simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
          subst hz
          split_ifs at hf with hlen
          cases hf
          have hv0 := node_valid R c s ⟨some f0, s0⟩ hz0 f0 rfl
          obtain ⟨hnd, hmem⟩ := collect_sound T _
            (fun w => idx ρ.entry (T (Function.update c j w.1)) = some j ∧
              NodeValid T R₀ idx ver R (Function.update c j w.1) w.2)
            (fun x s z hz w hw => by
              rw [run_nodeChild] at hz
              split_ifs at hz with hx
              · rw [support_map, Set.mem_image] at hz
                obtain ⟨y, hy, rfl⟩ := hz
                cases hy1 : y.1 with
                | none => simp [hy1] at hw
                | some g =>
                  simp only [hy1, Option.map_some, Option.some.injEq] at hw
                  subst hw
                  exact ⟨rfl, hx, node_valid R _ _ y hy g hy1⟩
              · simp only [support_pure, Set.mem_singleton_iff] at hz
                subst hz
                cases hw)
            _ ρ.need (pool (c j)) rfl (by simp [pool, Finset.nodup_toList]) s0 z1 hz1
          obtain ⟨s', hs', hsub⟩ := greedySel_prefix ρ.compat (c j) ρ.sib [] z1.1
          simp only [List.nil_append] at hs'
          have hval := greedySel_valid ρ.compat (c j) ρ.sib [] z1.1 (by simp) List.Pairwise.nil
          refine ⟨j, hj, f0, _, rfl, hv0, hlen, fun y hy => ?_, hval.2⟩
          have hy' : y ∈ z1.1 := hsub.subset (hs' ▸ hy)
          obtain ⟨hyp, hidx, hvy⟩ := hmem y hy'
          exact ⟨mem_pool.mp hyp, hval.1 y hy, hidx, hvy⟩

end Socket
