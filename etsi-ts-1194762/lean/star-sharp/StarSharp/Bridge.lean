-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import StarSharp.Statements
import Star.PosRun.Prefix

/-!
# S.3 Prefix across proofs, and the bridge (P1)

* `hashMultCard` (M): `HashMult S m`, since a set of proofs has at most `m` elements.
* `eagerTablePrefix` (P₂): in every table `F` of the eager table, if `c` and `c'` agree below `j`,
  proof `i` sits at `j` in `F c` and proof `i'` at `j` in `F c'`, the two hash inputs are equal.
  The proof is that of `eagerTable_hashOf_eq` (`Star/PosRun/Prefix.lean`) with `i'` on the second
  side: `lockstep` gives the same fresh input at `j` in both runs, whichever proofs sit there.
* `eagerTablePosMult` (B): fix `j` and `c`. Every proof `i` that sits at `j` in some
  `F (update c j x)` has the hash input of a fixed such proof `i₀` (P₂: `update c j x` and
  `update c j x₀` agree below `j`). So the set has at most `d` elements, by `HashMult S d`.
-/

open OracleComp OracleSpec Rewinding

namespace Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- **(M)** The multiplicity is at most the number of proofs. -/
theorem hashMultCard (S : StarSetting m Stmt Proof Commit H Chal Out) :
    hashMultCardStatement S :=
  fun _ => (Set.ncard_le_card _).trans (by simp)

section eager
variable [DecidableEq H] [Fintype Chal] [Inhabited Chal]

/-- **(P₂) Prefix across proofs.** -/
theorem eagerTablePrefix (S : StarSetting m Stmt Proof Commit H Chal Out) :
    eagerTablePrefixStatement S := by
  intro P q F hF c c' j hcc i i' hi hi'
  obtain ⟨w, hw⟩ := eagerTable_run_facts S P q hF
  obtain ⟨y, hy⟩ := support_nonempty ((simulateQ (tapeFusedImpl c) (proveVerify S P)).run
    ((((∅, []), 0) : FState H Chal), (w, fun _ => 0)))
  obtain ⟨y', hy'⟩ := support_nonempty ((simulateQ (tapeFusedImpl c') (proveVerify S P)).run
    ((((∅, []), 0) : FState H Chal), (w, fun _ => 0)))
  obtain ⟨hFy, -⟩ := hw c y hy
  obtain ⟨hFy', -⟩ := hw c' y' hy'
  rw [← hFy] at hi ⊢
  rw [← hFy'] at hi' ⊢
  have h1 : posIdx y.2.1.1.2 (S.hashOf i y.1.1) = some j := hi
  have h2 : posIdx y'.2.1.1.2 (S.hashOf i' y'.1.1) = some j := hi'
  obtain ⟨hj, hlog⟩ := posIdx_eq_some h1
  obtain ⟨hj', hlog'⟩ := posIdx_eq_some h2
  have hcc' : ∀ t < (j : ℕ), posAnswer c t = posAnswer c' t := fun t ht => by
    have htn : t < q + m := lt_trans ht j.isLt
    simp [posAnswer, htn, hcc ⟨t, htn⟩ ht]
  have := lockstep hcc' w (proveVerify S P) _ rfl rfl (fun z hz => (hw c z hz).2)
    y hy y' hy' j le_rfl hj hj'
  rw [hlog, hlog'] at this
  exact (Prod.mk.inj this).2

/-- **(B) The bridge.** -/
theorem eagerTablePosMult (S : StarSetting m Stmt Proof Commit H Chal Out) :
    eagerTablePosMultStatement S := by
  intro d hd P q F hF j c
  beta_reduce
  by_cases hne : ∃ i₀ x₀, (F (Function.update c j x₀)).idx i₀ = some j
  · obtain ⟨i₀, x₀, h₀⟩ := hne
    refine le_trans (Set.ncard_le_ncard (t := {i | ∃ o, S.hashOf i o =
      S.hashOf i₀ (F (Function.update c j x₀)).out}) ?_) (hd _)
    rintro i ⟨x, hx⟩
    refine ⟨_, eagerTablePrefix S P q F hF _ _ j (fun k hk => ?_) i i₀ hx h₀⟩
    rw [Function.update_of_ne (ne_of_lt hk), Function.update_of_ne (ne_of_lt hk)]
  · have hI : {i : Fin m | ∃ x, (F (Function.update c j x)).idx i = some j} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun i ⟨x, hx⟩ => hne ⟨i, x, hx⟩
    rw [hI, Set.ncard_empty]
    exact Nat.zero_le _

end eager

end Star
