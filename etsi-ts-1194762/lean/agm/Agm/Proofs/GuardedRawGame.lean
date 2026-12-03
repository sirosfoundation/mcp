-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.GuardedIssuerPort

/-! # Public refusals and successful raw issuance history -/
namespace Agm.Bbs

open OracleComp OracleSpec Star GroupModel.Interaction

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {F G H Lbl Out Input : Type} {L m : Nat} {Raw : Fin L → Type}
variable {Stmt Proof Commit : Fin m → Type}
variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]
variable [DecidableEq H] [DecidableEq G] [DecidableEq F]
variable {κ : Type} {sp : OracleSpec κ} [MonadLiftT ProbComp (OracleComp sp)]
variable (enc : (j : Fin L) → Raw j → F)
variable (allow : List F → Bool)
variable (A : AlgStarSetting F G m Stmt Proof Commit H Out) (env : Env sp G (EReq F Lbl) ERep)

/-- The guarded environment records a denial as an ordinary refused attempt.
The signed scalar eligibility test never changes the algebraic basis. -/
abbrev guardIssuerEnv : Env sp G (EReq F Lbl) ERep where
  σ := env.σ
  init := env.init
  step
    | .issue msgs => fun st => if allow msgs then (env.step (.issue msgs)).run st else pure ((none, []), st)
    | .h2c l => env.step (.h2c l)
    | .coins n => env.step (.coins n)

/-- Only successful attempts can justify a presentation or an encoding-collision witness. -/
def successfulRawHistory (h : List (RawIssueAttempt Raw F)) := h.filter (fun row => row.reply.isSome)

omit [Field F] [SampleableType F] [DecidableEq F] in
theorem rawSignedVectors_successful (h : List (RawIssueAttempt Raw F)) :
    rawSignedVectors (successfulRawHistory h) = rawSignedVectors h := by
  induction h with
  | nil => rfl
  | cons row rest ih =>
    cases hr : row.reply <;> simp [successfulRawHistory, rawSignedVectors, hr] at ih ⊢ <;> exact ih

private abbrev historyState := GState F G H (env.σ × List (RawIssueAttempt Raw F))

private def keepSuccess : historyState (H := H) (Raw := Raw) env → historyState (H := H) (Raw := Raw) env :=
  GState.mapEnv (Prod.map id successfulRawHistory)

private def recordOnlySuccess (h : List (RawIssueAttempt Raw F))
    (r : RawRequest H Lbl Raw) (ans : RawResponse enc r) : List (RawIssueAttempt Raw F) :=
  match r with
  | .issue v => if ans.isSome then h ++ [⟨v, ans⟩] else h
  | .hash _ | .h2c _ | .coins _ => h

omit [Field F] [SampleableType F] [DecidableEq H] [DecidableEq F] in
private theorem record_success' (h : List (RawIssueAttempt Raw F))
    (r : RawRequest H Lbl Raw) (ans : RawResponse enc r) :
    successfulRawHistory (recordRawRequest enc h r ans) =
      recordOnlySuccess enc (successfulRawHistory h) r ans := by
  cases r with
  | hash _ | coins _ | h2c _ => rfl
  | issue _ => cases ans <;> simp [recordRawRequest, recordOnlySuccess, successfulRawHistory]

/-- The ordinary handler with a projected chronological history, retaining
all source replies and basis changes while observing successful issuance. -/
private noncomputable def successHandler : QueryImpl (RawSpec F G H Lbl enc)
    (StateT (historyState (H := H) (Raw := Raw) env) (OracleComp sp)) := fun q st => do
  let (reply, next) ← (handler A env (encodeExplained enc q)).run (st.mapEnv Prod.fst)
  pure (reply, ⟨next.basis, next.cache, next.envState, recordOnlySuccess enc st.envState.2 q.value.data reply.data⟩)

omit [DecidableEq F] in
private theorem successful_step (q : (RawSpec F G H Lbl enc).Domain) (st : historyState (H := H) (Raw := Raw) env) :
    Prod.map id (keepSuccess (H := H) env) <$> (rawGameHandler enc A env q).run st =
      (successHandler enc A env q).run (keepSuccess (H := H) env st) := by
  change Prod.map id (keepSuccess (H := H) env) <$> (do
    let (reply, next) ← (handler A env (encodeExplained enc q)).run (st.mapEnv Prod.fst)
    pure (reply, ⟨next.basis, next.cache, next.envState, recordRawRequest enc st.envState.2 q.value.data reply.data⟩)) = _
  simp only [map_bind, map_pure]
  apply bind_congr
  intro z
  have hz := record_success' enc st.envState.2 q.value.data z.1.data
  simp only [keepSuccess, GState.mapEnv, Prod.map, id, hz]
  rfl

omit [DecidableEq F] in
private theorem public_guard_step (q : (RawSpec F G H Lbl enc).Domain) (st : historyState (H := H) (Raw := Raw) env) :
    (successHandler enc A (guardIssuerEnv allow env) q).run st =
      match refusedRaw (G := G) enc (fun v => allow (encodeVector enc v)) q.value.data with
      | none => (successHandler enc A env q).run st
      | some rejected => pure (rejected, st) := by
  rcases q with ⟨⟨r, gs⟩, cs⟩
  cases r with
  | hash h => cases hc : st.cache (h, gs ()) <;> simp [successHandler, encodeExplained, RawRequest.encoded,
      handler, refusedRaw, StateT.run, GState.mapEnv, hc]
  | coins n => simp [successHandler, encodeExplained, RawRequest.encoded, handler, refusedRaw, guardIssuerEnv, StateT.run]
  | h2c l => simp [successHandler, encodeExplained, RawRequest.encoded, handler, refusedRaw, guardIssuerEnv, StateT.run]
  | issue v =>
    cases hw : allow (encodeVector enc v) <;> simp [successHandler, encodeExplained, RawRequest.encoded,
      handler, refusedRaw, guardIssuerEnv, StateT.run, GState.mapEnv, recordOnlySuccess, hw]; rfl

omit [DecidableEq F] in
private theorem successProgram {α : Type} (P : OracleComp (RawSpec F G H Lbl enc) α)
    (st : historyState (H := H) (Raw := Raw) env) :
    Prod.map id (keepSuccess (H := H) env) <$> (simulateQ (rawGameHandler enc A env) P).run st =
      (simulateQ (successHandler enc A env) P).run (keepSuccess (H := H) env st) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← successful_step, bind_map_left]
    exact bind_congr (fun z => ih z.1 z.2)

omit [DecidableEq F] in
private theorem filterProgram {α : Type} (P : OracleComp (RawSpec F G H Lbl enc) α)
    (st : historyState (H := H) (Raw := Raw) env) :
    (simulateQ (successHandler enc A (guardIssuerEnv allow env)) P).run st =
      (simulateQ (successHandler enc A env) (simulateQ (filterIssuer enc (fun v => allow (encodeVector enc v))) P)).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, public_guard_step, filterIssuer]
    cases hh : refusedRaw (G := G) enc (fun v => allow (encodeVector enc v)) q.value.data
    · simp only [simulateQ_spec_query]
      exact bind_congr (fun z => ih z.1 z.2)
    · simp only [pure_bind, simulateQ_pure, StateT.run_pure]
      exact ih _ st

/-- Both sides retain the ordinary verifier and extraction result. The guarded
side executes every original request and records failed attempts. After taking
successful history, it coincides with the baseline game for the filtered
algebraic client. -/
theorem guardedRawAlgRun (P : RawAlgProver F G H Lbl enc Input Out) (inp : Input) (gens : List G) :
    (fun z => (z.1, z.2.1, successfulRawHistory z.2.2)) <$>
        rawAlgRun enc A (guardIssuerEnv allow env) P inp gens =
      (fun z => (z.1, z.2.1, successfulRawHistory z.2.2)) <$>
        rawAlgRun enc A env (allowedAlgProver enc (fun v => allow (encodeVector enc v)) P) inp gens := by
  simp only [rawAlgRun, allowedAlgProver, map_bind, map_pure]
  apply bind_congr
  intro state
  have move (H' : Env sp G (EReq F Lbl) ERep) (source : OracleComp (RawSpec F G H Lbl enc) (Explained F Out (Grp G)))
      (start : historyState (H := H) (Raw := Raw) H') :
      ((simulateQ (rawGameHandler enc A H') source).run start >>= fun z =>
          ((seqFin fun i => verifyAt (sp := sp) A (A.S.hashOf i z.1.value.data)).run z.2) >>= fun s =>
            pure ((⟨A.S.accepts z.1.value.data s.1, z.1.value.data, s.2.basis,
                fun i => extractAt A s.2 z.1.value.data i⟩ : AlgResult A),
              s.2.envState.1, successfulRawHistory s.2.envState.2)) =
        ((simulateQ (successHandler enc A H') source).run (keepSuccess (H := H) H' start) >>= fun z =>
          ((seqFin fun i => verifyAt (sp := sp) A (A.S.hashOf i z.1.value.data)).run z.2) >>= fun s =>
            pure ((⟨A.S.accepts z.1.value.data s.1, z.1.value.data, s.2.basis,
                fun i => extractAt A s.2 z.1.value.data i⟩ : AlgResult A), s.2.envState)) := by
    rw [← successProgram, bind_map_left]
    apply bind_congr
    intro z
    simp only [Prod.map_fst, Prod.map_snd, id, keepSuccess]
    rw [← loop_mapEnv_sp A (Prod.map id successfulRawHistory), bind_map_left]
    rfl
  rw [move, move]
  rw [filterProgram]
  rfl

end Agm.Bbs
