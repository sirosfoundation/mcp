-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Agree

/-!
# P6.10 (XT′) A tree proof's leaves on an eager table

For a tree proof with `Consistent`, an eager table `F` of the positional run, and a root node's
output `f` with `NodeValid` at centre `c`:
* `tree_rel`: every leaf below a node at level `m` agrees through round `m` with the node's table
  (`NodeValid.rel` with `TAgree` and `tagree_fork`);
* `tree_leaf`: on a path of length `μ` the output is an accepted table's; each round is accepted
  with the table's value at its position, so its `checks` hold and its challenge is that value
  (`leaf_round`);
* `take_ofFn_eq`: two paths that agree below `r` have the same prefix of length `r`.
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable (S : StarSetting M Stmt Proof Commit H Chal Out) (Pv : OracleComp (ProverSpec H Chal) Out)
  {q : ℕ} {F : (Fin (q + M) → Chal) → RunOut M q Out}
  (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S Pv q))) {μ : ℕ}
  (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
  (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)

omit [SampleableType Chal] in
include hF in
/-- **Every leaf below a node at level `m` agrees through round `m` with the node's table.** -/
theorem tree_rel (hcons : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).Consistent S)
    (R : List (RoundData M Chal)) (m : ℕ) (c : Fin (q + M) → Chal) (f : List ℕ → RunOut M q Out)
    (hR : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds.drop m = R)
    (hv : NodeValid F (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds
      (fun i r => r.idx i) (verRun S) R c f) (p : List ℕ) :
    TAgree tf stmtOf proofOf m (f p).out (F c).out :=
  NodeValid.rel F _ (fun i r => r.idx i) (verRun S)
    (fun m r r' => TAgree tf stmtOf proofOf m r.out r'.out)
    (fun m r => TAgree.refl tf stmtOf proofOf m r.out)
    (fun _ _ _ _ h h' => TAgree.trans tf stmtOf proofOf h h')
    (fun _ _ _ h => TAgree.mono tf stmtOf proofOf h)
    (fun m ρ R c c' j hR hcc hj hj' =>
      tagree_fork S Pv hF rnd ts A Q Pre tf stmtOf proofOf hcons m ρ R c c' j hR hcc hj hj')
    R m c f hR hv p

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- **An accepted leaf, round by round**: round `r`'s entry is at a position `j` and the
round's `checks` hold, with challenge `c j`. -/
theorem leaf_round (hcons : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).Consistent S)
    {c : Fin (q + M) → Chal}
    (hok : leafOK (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds
      (fun i r => r.idx i) (verRun S) c (F c) = true) (r : Fin μ) :
    ∃ j, (F c).idx (rnd r) = some j ∧ tf.checks (stmtOf (F c).out) (proofOf (F c).out) = true ∧
      tf.chal r (stmtOf (F c).out) (proofOf (F c).out) = c j := by
  have hmem : (⟨rnd r, ts.arity r - 1, (ts.arity r - 1) * (ts.round r).ell, (ts.round r).compat⟩ :
      RoundData M Chal) ∈ (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds := by
    rw [rounds_tree]
    exact List.mem_ofFn.mpr ⟨r, rfl⟩
  obtain ⟨j, hj, hv⟩ := leafOK_round hok hmem
  obtain ⟨e1, e2, -⟩ := hcons r (F c).out
  simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨j, hj, by rw [← e1]; exact hv.1, by rw [← e2]; exact hv.2⟩

omit [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- **Paths that agree below `r` have the same prefix of length `r`.** -/
theorem take_ofFn_eq {k : Fin μ → ℕ} (p p' : (r : Fin μ) → Fin (k r)) (r : ℕ)
    (h : ∀ r' : Fin μ, (r' : ℕ) < r → p r' = p' r') :
    (List.ofFn fun i => (p i : ℕ)).take r = (List.ofFn fun i => (p' i : ℕ)).take r := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.length_take, List.length_ofFn] at h1
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [h ⟨i, by omega⟩ (by simp; omega)]

omit [DecidableEq H] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- **On a path through every round the output is an accepted table's.** -/
theorem tree_leaf {m : ℕ} {c : Fin (q + M) → Chal} {f : List ℕ → RunOut M q Out}
    (hv : NodeValid F (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds
      (fun i r => r.idx i) (verRun S)
      ((LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds.drop m) c f)
    (L : List ℕ) (hL : μ ≤ m + L.length) :
    ∃ c', f L = F c' ∧ leafOK (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds
      (fun i r => r.idx i) (verRun S) c' (F c') = true := by
  obtain ⟨c', f', hv', hf'⟩ := NodeValid.sub F _ _ _ L hv
  have h0 : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds.drop (m + L.length) =
      [] := List.drop_eq_nil_of_le (by rw [rounds_tree, List.length_ofFn]; exact hL)
  rw [h0] at hv'
  refine ⟨c', ?_, hv'.2⟩
  rw [← hv'.1 [], ← hf' [], List.append_nil]

end Socket
