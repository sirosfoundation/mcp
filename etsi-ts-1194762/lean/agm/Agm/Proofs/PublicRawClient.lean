-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RawClient
import Agm.Proofs.SigningKeyRecovery

/-! # The typed algebraic client may query the public signing hash -/
namespace Agm.Bbs

open OracleComp OracleSpec GroupModel.Interaction

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {F G H Lbl Out Input α : Type} {L : Nat} {Raw : Fin L → Type}
variable (enc : (j : Fin L) → Raw j → F)

/-- The extra raw query carries the public signing-hash input. The ordinarily
verified presentation challenges retain their original role and typed key. -/
abbrev PublicRawRequest (F H Lbl : Type) (Raw : Fin L → Type) := RawRequest H Lbl Raw ⊕ List F

abbrev PublicRawResponse : PublicRawRequest F H Lbl Raw → Type
  | .inl r => RawResponse enc r
  | .inr _ => F

abbrev PublicRawSpec (F G H Lbl : Type) {Raw : Fin L → Type} (enc : (j : Fin L) → Raw j → F) :=
  explainedSpec F (Grp G) (PublicRawRequest F H Lbl Raw) (PublicRawResponse enc)

variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [Fintype F]

abbrev PublicRawProver (F G H Lbl : Type) [Field F] [AddCommGroup G] [Module F G]
    {Raw : Fin L → Type} (enc : (j : Fin L) → Raw j → F) (Input Out : Type) :=
  Adversary F (Grp G) Input (PublicRawRequest F H Lbl Raw) (PublicRawResponse enc) Out

/-- Public table misses use private uniform scalar draws in the ordinary
algebraic client. Repeated public queries consult the same simulated cell. -/
noncomputable def coinScalar : Fin (Fintype.card F - 1 + 1) ≃ F :=
  (finCongr (Nat.sub_add_cancel (Fintype.card_pos : 0 < Fintype.card F))).trans (Fintype.equivFin F).symm

/-- Interpret one query while preserving the original raw issuer and verifier ports. -/
noncomputable def compilePublicStep : QueryImpl (PublicRawSpec F G H Lbl enc)
    (StateT (ScalarTable F) (OracleComp (RawSpec F G H Lbl enc)))
  | ⟨⟨.inl r, gs⟩, cs⟩ => StateT.lift ((RawSpec F G H Lbl enc).query ⟨⟨r, gs⟩, cs⟩)
  | ⟨⟨.inr key, gs⟩, cs⟩ => fun st => match st key with
      | some e => pure (⟨e, fun _ => []⟩, st)
      | none => do
          let result ← (RawSpec F G H Lbl enc).query ⟨⟨.coins (Fintype.card F - 1), gs⟩, cs⟩
          let e := coinScalar result.data
          pure (⟨e, result.groups⟩, Function.update st key (some e))

/-- Resolve the independent public table within the raw algebraic interface. -/
noncomputable def compilePublic (p : OracleComp (PublicRawSpec F G H Lbl enc) α) (st : ScalarTable F) :
    OracleComp (RawSpec F G H Lbl enc) α := Prod.fst <$> (simulateQ (compilePublicStep enc) p).run st

/-- Both freshness branches preserve the supplied group's algebraicity. A
public query which hits the cache supplies no new group elements. -/
theorem compilePublic_algebraic (p : OracleComp (PublicRawSpec F G H Lbl enc) (Explained F Out (Grp G)))
    (st : ScalarTable F) (gs : Groups (Grp G)) (h : IsAlgebraic gs p) : IsAlgebraic gs (compilePublic enc p st) := by
  induction p using OracleComp.inductionOn generalizing st gs with
  | pure _ => simpa [compilePublic] using h
  | query_bind q next ih =>
    rw [isAlgebraic_query] at h
    unfold compilePublic
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rcases q with ⟨⟨r, groups⟩, cs⟩
    cases r with
    | inl r =>
      simp only [compilePublicStep, StateT.run_lift, bind_assoc, pure_bind]
      rw [isAlgebraic_query]
      exact ⟨h.1, fun ans => ih ans st _ (h.2 ans)⟩
    | inr key =>
      cases hs : st key with
      | some a =>
        simp only [compilePublicStep, StateT.run, hs, pure_bind]
        have hg : extend gs (fun _ => []) = gs := by funext i; simp [extend]
        exact ih ⟨a, fun _ => []⟩ st gs (by simpa only [hg] using h.2 ⟨a, fun _ => []⟩)
      | none =>
        simp only [compilePublicStep, StateT.run, hs, bind_assoc, pure_bind]
        rw [isAlgebraic_query]
        exact ⟨h.1, fun ans => ih ⟨coinScalar ans.data, ans.groups⟩ _ _ (h.2 ⟨coinScalar ans.data, ans.groups⟩)⟩

/-- Use the honest, independent public simulation for a certified typed prover. -/
noncomputable def simulatePublicProver (p : PublicRawProver F G H Lbl enc Input Out) :
    RawAlgProver F G H Lbl enc Input Out where
  main input := compilePublic enc (p.main input) (fun _ => none)
  algebraic input := compilePublic_algebraic enc _ _ _ (p.algebraic input)

variable [SampleableType F]

omit [DecidableEq F] in
/-- The compiler's finite coin matches the public scalar draw exactly. -/
theorem coinScalar_law : (coinScalar (F := F) <$> ($ᵗ (Fin (Fintype.card F - 1 + 1)))) =ᵈ ($ᵗ F) := by
  apply EvalDistEq.of_forall_prEvent_eq
  intro event
  simpa only [prEvent_norm] using SampleableType.prEvent_uniformSample_equiv (coinScalar (F := F)) event

omit [AddCommGroup G] [Module F G] [SampleableType F] in
/-- A public signing hash query is never an issue, presentation FS hash or
hash-to-curve request in the independent simulation. -/
theorem compilePublic_budget (p : OracleComp (PublicRawSpec F G H Lbl enc) α) (st : ScalarTable F)
    (charge : RawRequest H Lbl Raw → Bool) (bound : Nat) (hc : ∀ n, charge (.coins n) = false)
    (h : IsQueryBoundP p (fun q => (q.value.data.elim charge (fun _ => false)) = true) bound) :
    IsQueryBoundP (compilePublic enc p st) (fun q => charge q.value.data = true) bound := by
  unfold compilePublic
  rw [isQueryBoundP_map_iff]
  refine h.simulateQ_run_StateT_of_step (fun q table => ?_) st
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | inl r =>
    have queryBound : IsQueryBoundP
        (liftM ((RawSpec F G H Lbl enc).query ⟨⟨r, gs⟩, cs⟩) : OracleComp (RawSpec F G H Lbl enc) _)
        (fun q => charge q.value.data = true) (if charge r = true then 1 else 0) := by
      refine (isQueryBoundP_query_iff _ _ _).2 (fun hc' => ?_)
      change charge r = true at hc'
      simp only [hc', ite_true]
      exact Nat.one_pos
    exact isQueryBoundP_bind (m := 0) queryBound (fun _ _ => isQueryBoundP_pure _ _ 0)
  | inr key =>
    cases he : table key with
    | some e =>
      simp only [compilePublicStep, StateT.run, he]
      exact isQueryBoundP_pure _ _ _
    | none =>
      simp only [compilePublicStep, StateT.run, he]
      exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [hc]))
        (fun _ _ => isQueryBoundP_pure _ _ 0)

end Agm.Bbs
