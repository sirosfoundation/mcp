import CredProofs.Theory.Trees.CostCollect

/-! App. D.C. Lookup costs and success probabilities of a branching tree node. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding MeasureTheory ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {M P : ℕ} {Chal α : Type} [DecidableEq Chal] [Fintype Chal]
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

/-- Expected additional lookups of a node entered with its table output. -/
noncomputable def treeNodeCost (R : List (RoundData M Chal)) (c : Fin P → Chal) : ℝ≥0∞ :=
  expectedCalls ((simulateQ (coins (S := ℕ) + counted T)
    (treeNode R₀ idx ver R c (T c))).run 0)

/-- Probability the node entered with its table output returns a subtree. -/
noncomputable def treeNodeMass (R : List (RoundData M Chal)) (c : Fin P → Chal) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
    (treeNode R₀ idx ver R c (T c))).run 0}[z.1.isSome]

/-- On a coordinate line, a candidate succeeds when its position agrees with the centre
and the subtree at the candidate succeeds. -/
noncomputable def treeBranchMass (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (j : Fin P) (c : Fin P → Chal) : ℝ≥0∞ :=
  if idx ρ.entry (T c) = some j then treeNodeMass T R₀ idx ver R c else 0

/-- A candidate costs one lookup and recurses when its position agrees with the centre. -/
noncomputable def treeBranchCost (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (j : Fin P) (c : Fin P → Chal) : ℝ≥0∞ :=
  1 + if idx ρ.entry (T c) = some j then treeNodeCost T R₀ idx ver R c else 0

/-- The expected cost of the sampled siblings, conditional on entering their collection. -/
noncomputable def treeSiblingsCost (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (j : Fin P) (c : Fin P → Chal) : ℝ≥0∞ :=
  collectCost
    (fun x => treeBranchMass T R₀ idx ver ρ R j (Function.update c j x))
    (fun x => 1 - treeBranchMass T R₀ idx ver ρ R j (Function.update c j x))
    (fun x => treeBranchCost T R₀ idx ver ρ R j (Function.update c j x))
    ρ.need (Finset.univ.erase (c j))

theorem treeBranchMass_le_one (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (j : Fin P) (c : Fin P → Chal) : treeBranchMass T R₀ idx ver ρ R j c ≤ 1 := by
  unfold treeBranchMass
  split_ifs
  · exact prEvent_le_one _
  · exact zero_le

private theorem expectedCalls_treeSiblings (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (c : Fin P → Chal) (j : Fin P) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (collectChildren
      (lsample P Chal α) (nodeChild idx ρ c j (treeNode R₀ idx ver R)) ρ.need (pool (c j)))).run 0) =
      treeSiblingsCost T R₀ idx ver ρ R j c := by
  rw [expectedCalls_collectChildren T _ _ _ (by simp [pool, Finset.nodup_toList])]
  unfold treeSiblingsCost
  have hmass (x : Chal) : Pr{let z ← (simulateQ (coins (S := ℕ) + counted T)
      (nodeChild idx ρ c j (treeNode R₀ idx ver R) x)).run 0}[z.1.isSome] =
      treeBranchMass T R₀ idx ver ρ R j (Function.update c j x) := by
    rw [run_nodeChild]
    unfold treeBranchMass treeNodeMass
    split_ifs
    · simp only [prEvent_map, Option.isSome_map]
      exact counted_prEvent_start T _ _ (fun a : Option (List ℕ → α) => a.isSome)
    · simp
  have hcost (x : Chal) : expectedCalls ((simulateQ (coins (S := ℕ) + counted T)
      (nodeChild idx ρ c j (treeNode R₀ idx ver R) x)).run 0) =
      treeBranchCost T R₀ idx ver ρ R j (Function.update c j x) := by
    rw [run_nodeChild]
    unfold treeBranchCost treeNodeCost
    split_ifs
    · rw [expectedCalls_map_output (Option.map fun f => (x, f)),
        expectedCalls_counted_start]
      simp
    · simp
  simp_rw [prEvent_not_eq_one_sub, hmass, hcost]
  simp [pool]

omit [DecidableEq Chal] [Fintype Chal] in
theorem sum_tree_position (c : Fin P → Chal) (ρ : RoundData M Chal) (j : Fin P)
    (hj : idx ρ.entry (T c) = some j) (f : Fin P → ℝ≥0∞) :
    (∑ i, if idx ρ.entry (T c) = some i then f i else 0) = f j := by
  rw [Finset.sum_eq_single j (fun i _ h => by simp [hj, Ne.symm h]) (by simp)]
  simp [hj]

/-- The next level adds sibling costs weighted by success of the original subtree. -/
theorem treeNodeCost_cons (ρ : RoundData M Chal) (R : List (RoundData M Chal))
    (c : Fin P → Chal) :
    treeNodeCost T R₀ idx ver (ρ :: R) c = treeNodeCost T R₀ idx ver R c +
      ∑ j, treeBranchMass T R₀ idx ver ρ R j c * treeSiblingsCost T R₀ idx ver ρ R j c := by
  let B := ∑ j, if idx ρ.entry (T c) = some j then treeSiblingsCost T R₀ idx ver ρ R j c else 0
  unfold treeNodeCost
  rw [treeNode_cons, simulateQ_bind, StateT.run_bind]
  rw [expectedCalls_bind_option _ _ B 0]
  · simp only [mul_zero, add_zero, treeNodeMass, treeBranchMass, B, Finset.mul_sum, mul_ite, ite_mul,
      zero_mul, mul_zero]
  · rintro ⟨_ | f0, k⟩
    · simp
    · cases hj : idx ρ.entry (T c) with
      | none => simp [B, hj]
      | some j =>
        simp only [Option.isSome_some, ↓reduceIte, simulateQ_bind, StateT.run_bind,
          simulateQ_pure, StateT.run_pure]
        rw [show B = treeSiblingsCost T R₀ idx ver ρ R j c from sum_tree_position T idx c ρ j hj _]
        let G := fun kids =>
          let sel := greedySel ρ.compat (c j) ρ.sib [] kids
          if sel.length = ρ.sib then some (graft f0 sel) else none
        let collect := collectChildren (lsample P Chal α)
          (nodeChild idx ρ c j (treeNode R₀ idx ver R)) ρ.need (pool (c j))
        change expectedCalls (((simulateQ (coins (S := ℕ) + counted T) collect).run k)
          >>= fun z => pure (G z.1, z.2)) = (k : ℝ≥0∞) + treeSiblingsCost T R₀ idx ver ρ R j c
        calc
          _ = expectedCalls ((fun z => (G z.1, z.2)) <$>
                (simulateQ (coins (S := ℕ) + counted T) collect).run k) := by
              rw [map_eq_bind_pure_comp]
              rfl
          _ = _ := by
              rw [expectedCalls_map_output G, expectedCalls_counted_start, expectedCalls_treeSiblings]

end Socket

end CredProofs.Model.Trees
