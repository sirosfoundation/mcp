-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecForward
import DeviceBinding.SharpVecExact

/-! The previous one-call trial is exactly a public challenge client
with the log attached by the challenger. This identity holds without
admission, success or freshness hypotheses. The client takes the holder
secret and the raw record. Its only issuer input is the signing reply. -/

namespace DeviceBinding.SharpVec.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec
open SharpDate.Honest (fee)

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (x : BLSScalar) (policy : Policy L Raw)

variable (hash : Digest L N D)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.bases.pg.Y1))
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    (nonce : ProbComp PluginNonce) (initial : Table L N D)

abbrev Visible (L N D : ℕ) := Option PluginNonce × Result L N D

def attach (u : Visible L N D × Log L Raw) : Trial L N D Raw :=
  ⟨u.2,u.1.1,u.1.2⟩

def oneRequest : Client L N D Raw (Option Signature) := fun _ =>
  liftM ((Spec L N D Raw).query (.inr (pk,m)))

variable [DecidableEq (Address L N D)]

/-- There are no pre-nonce RO calls by this particular client. The
given prior cache is used unchanged when presentation starts. -/
noncomputable def answerRequest (response : Option Signature) (_ : Table L N D) :
    ProbComp (Visible L N D) :=
  match response with
  | none => pure (none,none,initial)
  | some σ => match request policy m pk with
    | none => pure (none,none,initial)
    | some u => do
      let n ← nonce
      Prod.mk (some n) <$> threeRead p n hash cyclic (credential h u σ) initial

noncomputable def oneClient :=
  report (oneRequest m pk) (answerRequest p policy hash cyclic m pk h nonce initial)

local notation "client" => oneClient p policy hash cyclic m pk h nonce initial
local notation "run" => trial p hash cyclic x policy m pk h nonce initial

theorem one_budget : IsQueryBoundP ((client) p) (fun t => t.isRight = true) 1 := by
  apply report_calls
  simp [oneRequest]

theorem one_law :
    attach <$> challenge p x policy (client) = run := by
  rw [oneClient,report_law]
  simp only [start,attempts,oneRequest,simulateQ_spec_query,phase,StateT.run,
    publicStep,bind_assoc,pure_bind,map_bind,map_pure,trial]
  refine bind_congr fun e => ?_
  cases hs : issue p x policy m pk e with
  | none =>
    simp [reply,successful,entry,hs,answerRequest,attach,stopped]
  | some a =>
    have log := (exact_entry p x policy m pk e hs).2
    have req : request policy m pk = some a.input :=
      (request_iff policy m pk a.input).mpr
        ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
    simp [reply,successful,entry,hs,answerRequest,req,afterIssue,attach]
    rfl

theorem client_success (setup : Setup p x)
    (ok : Admissible p policy m pk h) :
    Pr{let z ← challenge p x policy (client)}[
      Success p hash x policy m pk (attach z)] = (1 - fee) ^ (N + 2) := by
  have law := success_exact p hash cyclic x initial policy m pk h nonce setup ok
  rw [← one_law,prEvent_map] at law
  exact law

end DeviceBinding.SharpVec.Honest.Online
