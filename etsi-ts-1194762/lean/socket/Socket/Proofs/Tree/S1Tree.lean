-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.S1
import Socket.Statements.S1Tree

/-!
# P3.3 (S1_T) Completeness for a mixed layout

`s1Tree : s1TreeStatement S Lay h hin δ`. As (S1) (`Socket/Proofs/S1.lean`), with one prover per
proof of the layout:
* some prover returns `INVALID` with probability at most `Σ_t δ_t` (`prEvent_seqDep_none_le`);
* when every prover returns a proof, the assembled output passes `ok` and carries the statements
  and proofs (`AssembleOK`), and every entry belongs to a proof (`Covers`) whose returned proof is
  accepted there (`LayoutProof.accepts_of`): a pair proof by `ProverComplete`; a round of a tree
  proof by `TreeProverComplete`, the round's checks and challenge being the tree's (`Consistent`)
  and its hash input `hin` of the transcript (`HashLink`).
-/

open OracleComp OracleSpec ENNReal MeasureTheory

namespace Socket

open Star

variable {M n : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

omit [DecidableEq H] [SampleableType Chal] in
/-- **An entry of a proof accepts its honestly returned proof.** -/
theorem LayoutProof.accepts_of (S : StarSetting M Stmt Proof Commit H Chal Out) (i : Fin M)
    {W : Type} (f : H → Chal) : ∀ (lp : LayoutProof M Chal Out) (hin : lp.Hin H)
    (rel : lp.StmtT S → W → Prop) (pr : Prover H Chal (lp.StmtT S) W (lp.ProofT S)) (δ : ℝ≥0∞),
    lp.Covers i → lp.Consistent S → lp.HashLink S hin → lp.Complete S hin rel pr δ →
    ∀ (s : lp.StmtT S) (w : W), rel s w → ∀ π, some π ∈ support (simulateQ (fnImpl f) (pr s w)) →
    ∀ o, S.ok o = true → lp.stmtAt S o = s → lp.proofAt S o = π →
      (S.fs i).accepts (S.stmt i o) (S.proof i o) (f (S.hashOf i o)) = true
  | .pair j _, _, rel, pr, δ, hcov, _, _, hc, s, w, hw, π, hπ, o, _, hs, hp => by
      cases hcov
      simp only [LayoutProof.stmtAt, LayoutProof.proofAt] at hs hp
      rw [StarSetting.hashOf, hs, hp]
      exact (hc s w hw f).2 π hπ
  | .tree _ rnd _ _ _ _ tf stmtOf proofOf, hin, rel, pr, δ, hcov, hcons, hlink, hc, s, w, hw, π,
      hπ, o, hok, hs, hp => by
      obtain ⟨r, rfl⟩ := hcov
      simp only [LayoutProof.stmtAt, LayoutProof.proofAt] at hs hp
      obtain ⟨hch, hcl⟩ := (hc s w hw f).2 π hπ
      obtain ⟨e1, e2, -⟩ := hcons r o
      rw [CompactFS.accepts, e1, e2, hlink o hok r, hs, hp, hch, hcl]
      simp

omit [DecidableEq H] [SampleableType Chal] in
/-- A proof returns `INVALID` with probability at most its stated `δ`. -/
theorem LayoutProof.none_le (S : StarSetting M Stmt Proof Commit H Chal Out) {W : Type}
    (f : H → Chal) : ∀ (lp : LayoutProof M Chal Out) (hin : lp.Hin H)
    (rel : lp.StmtT S → W → Prop) (pr : Prover H Chal (lp.StmtT S) W (lp.ProofT S)) (δ : ℝ≥0∞),
    lp.Complete S hin rel pr δ → ∀ (s : lp.StmtT S) (w : W), rel s w →
      Pr{let r ← simulateQ (fnImpl f) (pr s w)}[r = none] ≤ δ
  | .pair _ _, _, _, _, _, hc, s, w, hw => (hc s w hw f).1
  | .tree _ _ _ _ _ _ _ _ _, _, _, _, _, hc, s, w, hw => (hc s w hw f).1

omit [DecidableEq H] [SampleableType Chal] in
/-- **(S1_T) Completeness for a mixed layout.** -/
theorem s1Tree (S : StarSetting M Stmt Proof Commit H Chal Out) (Lay : TreeLayout M Chal Out n)
    (h : HonestL S Lay) (hin : (t : Fin n) → (Lay.proof t).Hin H) (δ : Fin n → ℝ≥0∞) :
    s1TreeStatement S Lay h hin δ := by
  intro hcov hcons hlink hc hasm req cred hv f
  unfold HonestT.present
  simp only [simulateQ_bind, fnImpl_liftComp, simulateQ_pure, simulateQ_seqDep]
  refine le_prEvent_bind_of_support _ _ _ fun o ho => ?_
  set g : (t : Fin n) → ProbComp (Option ((Lay.proof t).ProofT S)) := fun t =>
    simulateQ (fnImpl f) (h.prover t (h.stmt t (h.pub req cred o)) (h.wit t cred o))
  have hnone := (prEvent_seqDep_none_le g).trans (Finset.sum_le_sum fun t _ =>
    LayoutProof.none_le S f (Lay.proof t) (hin t) (h.rel t) (h.prover t) (δ t) (hc t) _ _
      (hv o ho t))
  calc 1 - ∑ t, δ t ≤ 1 - Pr{let r ← seqDep (β := fun t => Option ((Lay.proof t).ProofT S)) g}[
        ∃ t, r t = none] := tsub_le_tsub_left hnone 1
    _ = Pr{let r ← seqDep (β := fun t => Option ((Lay.proof t).ProofT S)) g}[
        ¬ ∃ t, r t = none] := (prEvent_not_eq_one_sub _ _).symm
    _ ≤ _ := by
        simp only [bind_pure_comp]
        rw [Functor.map_map]
        refine prEvent_mono_of_support _ _ _ fun rs hrs hn => ?_
        have hall : ∀ t, (rs t).isSome := fun t =>
          Option.isSome_iff_ne_none.mpr fun e => hn ⟨t, e⟩
        have ha : allSome rs = some fun t => (rs t).get (hall t) := by
          simp only [allSome, dite_eq_left hall]
        obtain ⟨hok, hsp⟩ := hasm req cred o ho fun t => (rs t).get (hall t)
        refine ⟨_, by rw [ha]; rfl, ?_⟩
        simp only [StarSetting.accepts, hok, Bool.true_and, List.all_eq_true, List.mem_finRange,
          forall_const]
        intro i
        obtain ⟨t, ht⟩ := hcov i
        refine LayoutProof.accepts_of S i f (Lay.proof t) (hin t) (h.rel t) (h.prover t) (δ t) ht
          (hcons t) (hlink t) (hc t) _ _ (hv o ho t) _ ?_ _ hok (hsp t).1 (hsp t).2
        rw [Option.some_get]
        exact support_seqDep g rs hrs t

end Socket
