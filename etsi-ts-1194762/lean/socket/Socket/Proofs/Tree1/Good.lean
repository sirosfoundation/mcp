-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Tree1.Cost
import Mathlib.Data.List.GetD

/-!
# P4.7 (XT₁) The extraction witnesses are right

For an accepted centre `c` of an eager table `F` of the positional run and a proof of the layout
with a valid selection at the position `j` of its entry `i` (`treeCore_shape`), the witnesses
`buildWit` are right (`good_of_sel`):
* a pair proof: the base and the selected rerun are a transcript pair (same statement and first
  message, `eagerTable_stmt_firstMsg_eq`; different challenges `c j ≠ x`), with compatible
  challenges;
* a one-round tree: the leaves are the base and the selected reruns (`leaves`); they share the
  entry's hash input (`eagerTable_hashOf_eq`), so, by `Consistent`, the tree's statement and
  transcript `pre 0`; each passes the tree's `checks` and carries its value as challenge; the
  values are pairwise compatible (the greedy selection, and symmetry); with one round, leaves
  whose paths agree through round `0` are the same leaf (edge coherence).
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- The facts of a selected rerun at position `j` for entry `i`. -/
def SelOK (S : StarSetting M Stmt Proof Commit H Chal Out) {q : ℕ}
    (F : (Fin (q + M) → Chal) → RunOut M q Out) (c : Fin (q + M) → Chal) (i : Fin M)
    (j : Fin (q + M)) (y : Chal × RunOut M q Out) : Prop :=
  y.1 ≠ c j ∧ y.2 = F (Function.update c j y.1) ∧ y.2.idx i = some j ∧ verRun S i y.2 y.1 = true

variable (S : StarSetting M Stmt Proof Commit H Chal Out) (Pv : OracleComp (ProverSpec H Chal) Out)
  {q : ℕ} {F : (Fin (q + M) → Chal) → RunOut M q Out}
  (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S Pv q)))

omit [SampleableType Chal] in
include hF in
/-- A selected rerun shares the entry's hash input with the base. -/
theorem sel_hashOf {c : Fin (q + M) → Chal} {i : Fin M} {j : Fin (q + M)}
    (hj : (F c).idx i = some j) {y : Chal × RunOut M q Out} (hy : SelOK S F c i j y) :
    S.hashOf i y.2.out = S.hashOf i (F c).out := by
  obtain ⟨-, hy2, hidx, -⟩ := hy
  rw [hy2] at hidx ⊢
  exact (eagerTable_hashOf_eq S Pv q hF (fun k hk =>
    (Function.update_of_ne (ne_of_lt hk) _ _).symm) hj hidx).symm

omit [SampleableType Chal] in
include hF in
theorem sel_stmt_firstMsg {c : Fin (q + M) → Chal} {i : Fin M} {j : Fin (q + M)}
    (hj : (F c).idx i = some j) {y : Chal × RunOut M q Out} (hy : SelOK S F c i j y) :
    S.stmt i (F c).out = S.stmt i y.2.out ∧
      (S.fs i).firstMsg (S.stmt i (F c).out) (S.proof i (F c).out) =
        (S.fs i).firstMsg (S.stmt i y.2.out) (S.proof i y.2.out) := by
  obtain ⟨-, hy2, hidx, -⟩ := hy
  rw [hy2] at hidx ⊢
  exact eagerTable_stmt_firstMsg_eq S Pv q hF (fun k hk =>
    (Function.update_of_ne (ne_of_lt hk) _ _).symm) hj hidx

omit [SampleableType Chal] in
include hF in
/-- **The witnesses of a valid selection are right.** -/
theorem good_of_sel {ℓ : ℕ} {c : Fin (q + M) → Chal} (hacc : accRun S c (F c) = true)
    (lp : LayoutProof M Chal Out) (hcons : lp.Consistent S) (hb : lp.Bounded ℓ)
    (h1 : lp.OneRound) {i : Fin M} (hi : lp.entry? = some i) {j : Fin (q + M)}
    (hj : (F c).idx i = some j) (sel : List (Chal × RunOut M q Out))
    (hlen : sel.length = lp.sib)
    (hall : ∀ y ∈ sel, SelOK S F c i j y ∧ lp.compat0 (c j) y.1 = true)
    (hpw : sel.Pairwise (fun z y => lp.compat0 z.1 y.1 = true)) :
    lp.Good S (F c).out (buildWit S (F c).out sel lp) := by
  have hbase : verRun S i (F c) (c j) = true := by
    obtain ⟨j', hj', hv⟩ := accRun_hT S F c hacc i
    rw [hj] at hj'; cases hj'; exact hv
  cases lp with
  | pair i' κ =>
    simp only [LayoutProof.entry?, Option.some.injEq] at hi
    subst hi
    simp only [LayoutProof.sib] at hlen
    obtain ⟨y, rfl⟩ : ∃ y, sel = [y] := List.length_eq_one_iff.mp hlen
    obtain ⟨hy, hcomp⟩ := hall y (by simp)
    obtain ⟨hst, hfm⟩ := sel_stmt_firstMsg S Pv hF hj hy
    obtain ⟨hx, -, -, hver⟩ := hy
    simp only [LayoutProof.Good, buildWit, List.head?_cons, Option.map_some, Option.getD_some]
    simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hbase hver
    rw [← hst] at hver hfm
    refine ⟨⟨hbase.1, hver.1, hfm, by rw [hbase.2, hver.2]; exact Ne.symm hx⟩, ?_⟩
    rw [hbase.2, hver.2]
    exact hcomp
  | tree μ rnd ts A Q Pre tf stmtOf proofOf =>
    simp only [LayoutProof.OneRound] at h1
    subst h1
    have h0 : (0 : ℕ) < 1 := Nat.one_pos
    simp only [LayoutProof.entry?, h0, dite_true, Option.some.injEq] at hi
    subst hi
    simp only [LayoutProof.sib, h0, dite_true] at hlen
    simp only [LayoutProof.compat0, h0, dite_true] at hall hpw
    obtain ⟨-, hbr⟩ := hb
    obtain ⟨hk, -, -, hsym⟩ := hbr ⟨0, h0⟩
    set r0 : Fin 1 := ⟨0, h0⟩ with hr0
    set o := (F c).out with ho
    set L : List (Chal × RunOut M q Out) := (c j, F c) :: sel with hLdef
    have hL : L.length = ts.arity r0 := by simp only [L, List.length_cons, hlen]; omega
    have hLok : ∀ y ∈ L, verRun S (rnd r0) y.2 y.1 = true ∧
        S.hashOf (rnd r0) y.2.out = S.hashOf (rnd r0) o := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hbase, rfl⟩
      · obtain ⟨hs, -⟩ := hall y hy
        exact ⟨hs.2.2.2, sel_hashOf S Pv hF hj hs⟩
    have hLpw : L.Pairwise (fun z y => (ts.round r0).compat z.1 y.1 = true) :=
      List.pairwise_cons.mpr ⟨fun y hy => (hall y hy).2, hpw⟩
    have hleaf : ∀ y ∈ L, tf.checks (stmtOf o) (proofOf y.2.out) = true ∧
        tf.chal r0 (stmtOf o) (proofOf y.2.out) = y.1 ∧
        tf.pre r0 (stmtOf o) (proofOf y.2.out) = tf.pre r0 (stmtOf o) (proofOf o) := by
      intro y hy
      obtain ⟨hv, hh⟩ := hLok y hy
      obtain ⟨e1, e2, e3⟩ := hcons r0 y.2.out
      obtain ⟨hst, hpre⟩ := e3 o hh
      have hpre0 := (hpre r0 le_rfl).1
      simp only [verRun, CompactFS.accepts, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨?_, ?_, ?_⟩
      · rw [← hst, ← e1]; exact hv.1
      · rw [← hst, ← e2]; exact hv.2
      · calc tf.pre r0 (stmtOf o) (proofOf y.2.out) =
              tf.pre r0 (stmtOf y.2.out) (proofOf y.2.out) := by rw [hst]
          _ = _ := hpre0
    have hw : ∀ p : (r : Fin 1) → Fin (ts.arity r),
        buildWit S o sel (LayoutProof.tree 1 rnd ts A Q Pre tf stmtOf proofOf) p =
          proofOf (L.getD ((p r0 : ℕ)) (c j, F c)).2.out := by
      intro p
      simp only [buildWit, h0, dite_true]
      generalize ((p ⟨0, h0⟩ : ℕ)) = a
      cases a with
      | zero => rfl
      | succ a =>
        simp only [L, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        cases sel[a]? <;> rfl
    have hget : ∀ p : (r : Fin 1) → Fin (ts.arity r), ∃ h : ((p r0 : ℕ)) < L.length,
        L.getD ((p r0 : ℕ)) (c j, F c) = L[((p r0 : ℕ))] :=
      fun p => ⟨by rw [hL]; exact (p r0).isLt, List.getD_eq_getElem _ _ _⟩
    have hmem : ∀ p : (r : Fin 1) → Fin (ts.arity r), L.getD ((p r0 : ℕ)) (c j, F c) ∈ L :=
      fun p => by obtain ⟨h, e⟩ := hget p; rw [e]; exact List.getElem_mem h
    refine ⟨⟨fun p => ?_, fun p p' r _ => ?_, fun p p' r hle => ?_, fun p p' r _ hne => ?_⟩,
      fun r => ⟨0, by
        obtain rfl : r = r0 := Subsingleton.elim _ _
        omega⟩, ?_⟩
    · rw [hw p]; exact (hleaf _ (hmem p)).1
    · obtain rfl : r = r0 := Subsingleton.elim _ _
      rw [hw p, hw p']
      exact (hleaf _ (hmem p)).2.2.trans (hleaf _ (hmem p')).2.2.symm
    · -- one round: agreeing through round `0` is the same path
      have hpp : p = p' := funext fun r' => by
        obtain rfl : r' = r := Subsingleton.elim _ _
        exact hle r' le_rfl
      rw [hpp]
    · obtain rfl : r = r0 := Subsingleton.elim _ _
      rw [hw p, hw p', (hleaf _ (hmem p)).2.1, (hleaf _ (hmem p')).2.1]
      obtain ⟨h1, e1⟩ := hget p
      obtain ⟨h2, e2⟩ := hget p'
      rw [e1, e2]
      have hab : ((p r0 : ℕ)) ≠ ((p' r0 : ℕ)) := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hLpw _ _ _ _ hlt
      · rw [hsym]
        exact List.pairwise_iff_getElem.mp hLpw _ _ _ _ hlt
    · rw [hw]
      rfl

end Socket
