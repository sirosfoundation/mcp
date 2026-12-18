-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestTape
import DeviceBinding.SharpHonestExact

/-! The previous one-call trial is exactly a public challenge client
with the log attached by the challenger. This identity holds without
admission, success or freshness hypotheses. The client takes the holder
secret and the raw record. Its only issuer input is the signing reply. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw St : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

variable (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (m : Raw) (pk : BlsG1) (h : BLSScalar)
    (nonce : ProbComp PluginNonce) (initial : Table)

abbrev Visible := Option PluginNonce × Result

def attach (u : Visible × Log Raw) : Trial Raw :=
  ⟨u.2,u.1.1,u.1.2⟩

def oneRequest : Client Raw (Option Signature) := fun _ =>
  liftM ((Spec Raw).query (.inr (pk,m)))

variable [DecidableEq Address]

/-- There are no pre-nonce RO calls by this particular client. The
given prior cache is used unchanged when presentation starts. -/
noncomputable def answerRequest (response : Option Signature) (_ : Table) :
    ProbComp Visible :=
  match response with
  | none => pure (none,none,initial)
  | some σ => match request policy m pk with
    | none => pure (none,none,initial)
    | some u => do
      let n ← nonce
      Prod.mk (some n) <$> threeRead p d n hash cyclic (credential h u σ) initial

noncomputable def oneClient :=
  report (oneRequest m pk) (answerRequest p policy d hash cyclic m pk h nonce initial)

local notation "client" => oneClient p policy d hash cyclic m pk h nonce initial
local notation "run" => trial p d hash cyclic x policy m pk h nonce initial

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

theorem one_bounded :
    attach <$> bounded p x policy 1 (client) =ᵈ run := by
  rw [← one_law]
  exact (bounded_law p x policy 1 (client)
    (one_budget p policy d hash cyclic m pk h nonce initial)).map _

theorem client_success (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v) :
    Pr{let z ← challenge p x policy (client)}[
      Success p d hash x policy m pk (attach z)] = (1 - fee) ^ 3 := by
  have law := success_exact p d hash cyclic x initial policy m pk h v nonce setup ok
  rw [← one_law,prEvent_map] at law
  exact law

end DeviceBinding.SharpDate.Honest.Online
