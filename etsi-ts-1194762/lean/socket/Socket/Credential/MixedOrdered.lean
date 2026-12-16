-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedDecision

/-! # Unsupported acceptance by the ordered checker

The same arbitrary two-phase client supplies the raw submission. The
ordered game retains the pre- and post-verifier snapshots, the release
decision and any refusal. Only the issuer, log, nonce, submission and
positive verdict are projected for the transfer. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star OracleObservation

variable {ι Front H Chal Out : Type} {Reply : ι → Type} {M : ℕ}
    {Stmt Proof Commit : Fin M → Type}
    {S : StarSetting M Stmt Proof Commit H Chal Out}
    (V : Ordered.Observer Front Reply H Chal) (read : Out → Option (Ordered.Packet Front Reply))

variable {F G Msg Nonce R₁ R₂ T : Type} {L P : ℕ} {I : Scheme F L}
    [DecidableEq H] [SampleableType Chal] [SampleableType Nonce]
    (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)

noncomputable def orderedRun :
    ProbComp (I.Key × List (Fin L → Msg) × Nonce × Out × Ordered.Report Front Reply H Chal) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  let (o,τ) ← (simulateQ roImpl (A.phase2 st n)).run σ
  (fun r => (k,log,n,o,r)) <$> Ordered.finish V (read o,τ)

variable [DecidableEq Chal]

theorem ordered_law (align : Aligned S V read) :
    (fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,positive z.2.2.2.2)) <$> orderedRun V read X J A =ᵈ
      (fun z => (z.1,z.2.1,z.2.2.1,z.2.2.2.1,S.accepts z.2.2.2.1 z.2.2.2.2)) <$>
        X.onlineOriginal J A := by
  simp only [orderedRun,onlineOriginal,game2,map_bind]
  apply EvalDistEq.bind_right
  rintro ⟨k,st,σ,log⟩
  apply EvalDistEq.bind_right
  intro n
  apply EvalDistEq.bind_right
  rintro ⟨o,τ⟩
  simpa only [map_pure,Functor.map_map,Function.comp_def,map_eq_bind_pure_comp,
    bind_assoc,pure_bind] using
    (decision_law S V read align o τ).map (fun b => (k,log,n,o,b))

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
    [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
    [Fintype Chal] [Inhabited Chal] [Fintype Nonce]
    (R : X.frame.PublicRelation) (binds : ∀ i, Stmt i → Nonce → Prop)
    (q₁ q₂ s : ℕ) (ν : Fin M → ℕ)

/-- Explanation does not inspect the verifier answers. The test can use
the public issuer key, nonce and submitted output. -/
theorem ordered_unsupported (align : Aligned S V read)
    (contract : X.Contract J A R binds q₁ q₂ s ν) (test : I.Public → Nonce → Out → Prop) :
    Pr{let z ← orderedRun V read X J A}[
      positive z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
        (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧ test (I.pk z.1) z.2.2.1 z.2.2.2.1 ∧
        ¬ ∃ u m, X.Explains J R (z.1,z.2.1,z.2.2.1,z.2.2.2.1,fun _ => default) u m] ≤
      X.loss J A q₁ q₂ ν := by
  let bad := fun z : I.Key × List (Fin L → Msg) × Nonce × Out × Bool =>
    z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
    (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧ test (I.pk z.1) z.2.2.1 z.2.2.2.1 ∧
    ¬ ∃ u m, X.Explains J R (z.1,z.2.1,z.2.2.1,z.2.2.2.1,fun _ => default) u m
  have eq := (ordered_law V read X J A align).prEvent_eq bad
  rw [prEvent_map,prEvent_map] at eq
  have le := contract.2.2.1 (fun k n o _ => test k n o)
  refine eq.le.trans ((prEvent_mono _ _ _ ?_).trans (le.1.trans le.2))
  rintro z ⟨ok,key,req,sel,no⟩
  exact ⟨⟨⟨ok,key,req⟩,sel⟩,no⟩

end Socket.Credential.Mixed
