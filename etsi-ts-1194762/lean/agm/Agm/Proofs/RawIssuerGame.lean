-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RawClient
import Agm.Proofs.R2Step

/-! # Coupling the adaptive raw issuance log to the scalar AGM execution -/
namespace Agm.Bbs
open OracleComp OracleSpec GroupModel.Interaction Star


variable {F G H Lbl Out Input : Type} {L m : Nat} {Raw : Fin L → Type}
variable {Stmt Proof Commit : Fin m → Type}
variable (enc : (j : Fin L) → Raw j → F)

def recordRawRequest (history : List (RawIssueAttempt Raw F)) :
    (r : RawRequest H Lbl Raw) → RawResponse enc r → List (RawIssueAttempt Raw F)
  | .issue values, reply => history ++ [⟨values, reply⟩]
  | .hash _, _ | .h2c _, _ | .coins _, _ => history

variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable [DecidableEq H] [DecidableEq G]
variable {κ : Type} {sp : OracleSpec κ} [MonadLiftT ProbComp (OracleComp sp)]
variable (A : AlgStarSetting F G m Stmt Proof Commit H Out) (env : Env sp G (EReq F Lbl) ERep)

private abbrev historyMap : env.σ × List (RawIssueAttempt Raw F) → env.σ × List (IssueAttempt F) :=
  Prod.map id (encodeAttempts enc)

noncomputable def rawGameHandler : QueryImpl (RawSpec F G H Lbl enc)
    (StateT (GState F G H (env.σ × List (RawIssueAttempt Raw F))) (OracleComp sp)) :=
  fun q st => do
    let (reply, next) ← (handler A env (encodeExplained enc q)).run (st.mapEnv Prod.fst)
    pure (reply, ⟨next.basis, next.cache, next.envState, recordRawRequest enc st.envState.2 q.value.data reply.data⟩)

private theorem rawGame_step (q : (RawSpec F G H Lbl enc).Domain)
    (st : GState F G H (env.σ × List (RawIssueAttempt Raw F))) :
    Prod.map id (GState.mapEnv (historyMap enc env)) <$> (rawGameHandler enc A env q).run st =
      (handler A (withIssuanceHistory env) (encodeExplained enc q)).run (st.mapEnv (historyMap enc env)) := by
  rcases q with ⟨⟨req, groups⟩, coeffs⟩
  cases req with
  | hash h =>
    cases hcache : st.cache (h, groups ()) <;>
      simp [rawGameHandler, encodeExplained, RawRequest.encoded, StateT.run, handler,
        GState.mapEnv, historyMap, recordRawRequest, hcache, Prod.map] <;> rfl
  | h2c label | coins label =>
    simp [rawGameHandler, encodeExplained, RawRequest.encoded, StateT.run, handler,
      GState.mapEnv, withIssuanceHistory, recordIssue, recordRawRequest, historyMap, Prod.map]
    rfl
  | issue v =>
    simp [rawGameHandler, encodeExplained, RawRequest.encoded, StateT.run, handler,
      GState.mapEnv, withIssuanceHistory, recordIssue, recordRawRequest, historyMap, encodeAttempts, Prod.map]
    rfl


theorem rawGame_program {α : Type} (p : OracleComp (RawSpec F G H Lbl enc) α)
    (st : GState F G H (env.σ × List (RawIssueAttempt Raw F))) :
    Prod.map id (GState.mapEnv (historyMap enc env)) <$> (simulateQ (rawGameHandler enc A env) p).run st =
      (simulateQ (handler A (withIssuanceHistory env)) (simulateQ (rawClientImpl enc) p)).run
        (st.mapEnv (historyMap enc env)) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, rawClientImpl, StateT.run_bind, map_bind]
    change _ = (handler A (withIssuanceHistory env) (encodeExplained enc q)).run
      (st.mapEnv (historyMap enc env)) >>= fun z =>
        (simulateQ (handler A (withIssuanceHistory env)) (simulateQ (rawClientImpl enc) (next z.1))).run z.2
    rw [← rawGame_step enc A env q st]
    erw [bind_map_left]
    exact bind_congr (fun z => ih z.1 z.2)

variable [DecidableEq F]

/-- Execute the algebraic prover on its typed requests and the scalar verifier
on its unchanged commitments and proofs. Every issuer reply, including a
refusal or a repeated vector, contributes an entry to the raw history. -/
noncomputable def rawAlgRun (P : RawAlgProver F G H Lbl enc Input Out) (inp : Input)
    (gens : List G) : OracleComp sp (AlgResult A × env.σ × List (RawIssueAttempt Raw F)) := do
  let state ← env.init
  let (out, st) ← (simulateQ (rawGameHandler enc A env) (P.main ⟨inp, fun _ => gens⟩)).run
    ⟨gens, fun _ => none, state, []⟩
  let o := out.value.data
  let (ω, st) ← (seqFin fun i => verifyAt (sp := sp) A (A.S.hashOf i o)).run st
  pure (⟨A.S.accepts o ω, o, st.basis, fun i => extractAt A st o i⟩, st.envState)

/-- Projecting the observed raw history gives exactly the existing scalar AGM
experiment, including its whole verifier result, log, and extractor output. -/
theorem rawAlgRun_encode (P : RawAlgProver F G H Lbl enc Input Out) (inp : Input) (gens : List G) :
    Prod.map id (historyMap enc env) <$> rawAlgRun enc A env P inp gens =
      algRunSt A (withIssuanceHistory env) (encodeAlgProver enc P) inp gens := by
  simp only [rawAlgRun, algRunSt, withIssuanceHistory, encodeAlgProver, bind_assoc, pure_bind, map_bind]
  apply bind_congr
  intro state
  let st : GState F G H (env.σ × List (RawIssueAttempt Raw F)) := ⟨gens, fun _ => none, state, []⟩
  have h := rawGame_program enc A env (P.main ⟨inp, fun _ => gens⟩) st
  change _ = (simulateQ (handler A (withIssuanceHistory env)) (simulateQ (rawClientImpl enc)
    (P.main ⟨inp, fun _ => gens⟩))).run (st.mapEnv (historyMap enc env)) >>= _
  rw [← h, bind_map_left]
  apply bind_congr
  intro pair
  dsimp only [Prod.map, id]
  rw [← loop_mapEnv_sp A (historyMap enc env), bind_map_left]
  simp only [map_pure]
  rfl

end Agm.Bbs
