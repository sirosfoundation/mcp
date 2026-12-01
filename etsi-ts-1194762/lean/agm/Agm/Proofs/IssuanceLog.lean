-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.IssuanceLog
import Agm.Proofs.R2Annex

namespace Agm.Bbs

open OracleComp OracleSpec

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [SampleableType F]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
variable [DecidableEq H] [DecidableEq G]

section Projection
variable {κ : Type} {sp : OracleSpec κ} [MonadLiftT ProbComp (OracleComp sp)]
variable (env : Env sp G (EReq F Lbl) ERep)

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]
  [DecidableEq G] [MonadLiftT ProbComp (OracleComp sp)] in
/-- One audited step has exactly the original reply and appends exactly its issuance observation. -/
theorem withIssuanceHistory_step (r : EReq F Lbl) (state : env.σ × List (IssueAttempt F)) :
    ((withIssuanceHistory env).step r).run state =
      (fun p => (p.1, p.2, recordIssue state.2 r p.1.1)) <$> (env.step r).run state.1 := by
  rw [map_eq_bind_pure_comp]
  rfl

/-- Erasing the audit trail recovers the original execution, including the prover output,
basis, extraction, and original final environment state. -/
theorem algRunSt_eraseIssuanceHistory (A : AlgStarSetting F G m Stmt Proof Commit H Out)
    (s : env.σ) (hinit : env.init = pure s) {Inp : Type}
    (P : AlgProver F G H (EReq F Lbl) ERep Inp Out) (inp : Inp) (gens : List G) :
    (fun z => (z.1, z.2.1)) <$> algRunSt A (withIssuanceHistory env) P inp gens =
      algRunSt A env P inp gens := by
  refine algRunSt_map A (withIssuanceHistory env) env (s, []) s ?_ hinit Prod.fst rfl ?_
    P inp gens
  · simp [withIssuanceHistory, hinit]
  · intro r state
    rw [withIssuanceHistory_step]
    simp

end Projection

/-- Membership in the successful transcript is equivalent to an observed successful reply. -/
theorem mem_successfulIssuances {F : Type} (history : List (IssueAttempt F))
    (messages : List F) (e : F) :
    (messages, e) ∈ successfulIssuances history ↔ ⟨messages, some e⟩ ∈ history := by
  simp only [successfulIssuances, List.mem_filterMap]
  constructor
  · rintro ⟨⟨ms, reply⟩, hmem, h⟩
    cases reply with
    | none => simp at h
    | some e' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hmem
  · intro h
    exact ⟨⟨messages, some e⟩, h, rfl⟩

/-- A successful request contributes one vector even if the signer reuses its cached response.
A failed request contributes zero vectors. All other requests preserve the vector list. -/
theorem signedVectors_recordIssue {F Lbl : Type} (history : List (IssueAttempt F))
    (r : EReq F Lbl) (reply : ERep r) :
    signedVectors (recordIssue history r reply) = signedVectors history ++
      (match r, reply with
      | .issue messages, some _ => [messages]
      | .issue _, none => []
      | .h2c _, _ => []
      | .coins _, _ => []) := by
  cases r with
  | h2c _ => simp [recordIssue]
  | issue _ => cases reply <;> simp [recordIssue, successfulIssuances, signedVectors]
  | coins _ => simp [recordIssue]

end Agm.Bbs
