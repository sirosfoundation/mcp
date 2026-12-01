-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.R2Annex

/-!
# Full issuance history for the annex game

One entry is appended for every issuance request, carrying the original vector and the actual
reply. Cached requests are still requests. A failed request is recorded with a `none` reply.
Hash, hash-to-curve and coin queries leave the history unchanged.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

/-- An issuance request and the plain reply delivered by the signing environment. -/
structure IssueAttempt (F : Type) where
  messages : List F
  reply : Option F

/-- The successful request vectors with their returned signature scalars, in request order. -/
def successfulIssuances {F : Type} (history : List (IssueAttempt F)) : List (List F × F) :=
  history.filterMap fun attempt => attempt.reply.map (attempt.messages, ·)

/-- The successful request vectors, retaining repetitions. -/
def signedVectors {F : Type} (history : List (IssueAttempt F)) : List (List F) :=
  (successfulIssuances history).map Prod.fst

/-- Update the history using the reply to this very request. -/
def recordIssue {F Lbl : Type} (history : List (IssueAttempt F)) :
    (r : EReq F Lbl) → ERep r → List (IssueAttempt F)
  | .issue messages, reply => history ++ [⟨messages, reply⟩]
  | .h2c _, _ => history
  | .coins _, _ => history

/-- Add an initially empty issuance history to an environment without changing any reply. -/
noncomputable abbrev withIssuanceHistory {F G Lbl κ : Type} {sp : OracleSpec κ}
    (env : Env sp G (EReq F Lbl) ERep) : Env sp G (EReq F Lbl) ERep where
  σ := env.σ × List (IssueAttempt F)
  init := do
    let s ← env.init
    pure (s, [])
  step r := fun st => do
    let (reply, s) ← (env.step r).run st.1
    pure (reply, s, recordIssue st.2 r reply.1)

section Annex

variable {F G G2 GT Lbl CtxB CtxR Out : Type} {k : ℕ}
variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G2] [Module F G2]
variable [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT] [DecidableEq Lbl]
variable [DecidableEq CtxB] [DecidableEq CtxR] [SampleableType F]

/-- Original honest environment state, its tracked rows, and its issuance history. -/
abbrev LoggedAnnexState (F Lbl : Type) (n0 nh : ℕ) :=
  (HState F Lbl × List (Option (Fin (n0 + nh)) → F)) × List (IssueAttempt F)

/-- One run of the original honest annex game at fixed key and generators, with its history. -/
noncomputable def loggedAnnexRun (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (ip : IssuerParams F) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) (x : F) (t : Fin (n0 + nh) → G) :
    ProbComp (AlgResult (annexAt pair bp2 (x • bp2) ao) × LoggedAnnexState F Lbl n0 nh) :=
  let env : ExplEnv F G (EReq F Lbl) (Fin (n0 + nh)) ERep := honestEnv ip x n0 nh genLbl
  algRunSt (annexAt pair bp2 (x • bp2) ao)
    (withIssuanceHistory (envH ip x n0 nh genLbl g t))
    P (inp (x • bp2)) ((env.gens g t).map Prod.fst)

/-- The original key and generator draws followed by one annex run with its full history. -/
noncomputable def annexIssuanceGame (pair : G →ₗ[F] G2 →ₗ[F] GT) (bp2 : G2)
    (ip : IssuerParams F) (n0 nh : ℕ) (genLbl : List Lbl)
    (ao : AnnexOut F G CtxB CtxR Out k) {Inp : Type}
    (P : AlgProver F G (AnnexH F G CtxB CtxR) (EReq F Lbl) ERep Inp Out)
    (inp : G2 → Inp) (g : G) :
    ProbComp (Σ x : F, (Fin (n0 + nh) → F) ×
      (AlgResult (annexAt pair bp2 (x • bp2) ao) × LoggedAnnexState F Lbl n0 nh)) := do
  let x ← $ᵗ F
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let run ← loggedAnnexRun pair bp2 ip n0 nh genLbl ao P inp g x (fun i => y i • g)
  pure ⟨x, y, run⟩

end Annex
end Agm.Bbs
