-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestMonitored
import DeviceBinding.SharpHonestClient

/-! A holder forwards the raw request and public holder point exactly
once. The wallet receives only the ordinary optional signing reply.
For comparison with the actual issuance, the tracked output preserves
this reply and the private draw. Neither is in the replay report.
Only the challenger attaches the successful log. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

abbrev ReplayOutput := Option PluginNonce × Captured
abbrev Tracked (d : Request) := Option Signature × ReplayOutput × Option (Draw d)

variable {Raw : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)
    (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (m : Raw) (pk : BlsG1) (h : BLSScalar)
    (nonce : ProbComp PluginNonce) (initial : Table)

def attachReplay (u : ReplayOutput × Log Raw) : Monitored Raw :=
  (⟨u.2,u.1.1,u.1.2.1⟩,u.1.2.2)

def attachTracked (u : Tracked d × Log Raw) : Option Signature × Scored Raw d :=
  (u.1.1,attachReplay (u.1.2.1,u.2),u.1.2.2)

def withReply (z : Scored Raw d) : Option Signature × Scored Raw d :=
  (z.1.1.log.head?.map Entry.reply,z)

variable [DecidableEq Address]

/-- The nonce is sampled only after the holder receives a signature.
There is no oracle access before the nonce in this client. Its wallet
starts with the given prior cache, including on an abort. -/
noncomputable def trackedAnswer (response : Option Signature) (_ : Table) :
    ProbComp (Tracked d) :=
  match response, request policy m pk with
  | some σ, some u => do
      let n ← nonce
      let r ← draws d
      (fun z => (some σ,(some n,z),some r)) <$>
        capture p d n hash cyclic (credential h u σ) r initial
  | _, _ => pure (response,(none,(none,initial),none,0),none)

local notation "answer" => trackedAnswer p policy d hash cyclic m pk h nonce initial

noncomputable def trackedClient :=
  report (oneRequest m pk) answer

noncomputable def replayClient :=
  report (oneRequest m pk) (fun response prior =>
    (fun z => z.2.1) <$> answer response prior)

local notation "C" => trackedClient p policy d hash cyclic m pk h nonce initial
local notation "P" => replayClient p policy d hash cyclic m pk h nonce initial
local notation "S" => scored p d hash cyclic x policy m pk h nonce initial
local notation "M" => monitored p d hash cyclic x policy m pk h nonce initial

theorem tracked_budget : IsQueryBoundP ((C) p) (fun t => t.isRight = true) 1 := by
  apply report_calls
  simp [oneRequest]

theorem replay_budget : IsQueryBoundP ((P) p) (fun t => t.isRight = true) 1 := by
  apply report_calls
  simp [oneRequest]

theorem tracked_law :
    attachTracked d <$> challenge p x policy C = withReply d <$> S := by
  rw [trackedClient,report_law]
  simp only [start,attempts,oneRequest,simulateQ_spec_query,phase,StateT.run,
    publicStep,bind_assoc,pure_bind,map_bind,map_pure,scored]
  refine bind_congr fun e => ?_
  cases hs : issue p x policy m pk e with
  | none =>
    simp [reply,successful,entry,hs,trackedAnswer,attachTracked,attachReplay,withReply,stopped]
  | some a =>
    have log := (exact_entry p x policy m pk e hs).2
    have req : request policy m pk = some a.input :=
      (request_iff policy m pk a.input).mpr
        ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
    simp [reply,successful,entry,hs,trackedAnswer,req,attachTracked,attachReplay,withReply]
    rfl

theorem traced_law :
    (fun u => (attachTracked d u).2) <$> challenge p x policy C = S := by
  have law := congrArg (fun z => Prod.snd <$> z)
    (tracked_law p x policy d hash cyclic m pk h nonce initial)
  simp only [Functor.map_map] at law
  exact law.trans (id_map _)

theorem replay_law : attachReplay <$> challenge p x policy P = M := by
  rw [monitored,← traced_law,trackedClient,replayClient,report_law,report_law]
  simp only [map_bind,bind_map_left,map_pure]
  rfl

theorem replay_bounded :
    attachReplay <$> bounded p x policy 1 P =ᵈ M := by
  rw [← replay_law]
  exact (bounded_law p x policy 1 P
    (replay_budget p policy d hash cyclic m pk h nonce initial)).map _

theorem replay_original :
    (fun z => (attachReplay z).1) <$> challenge p x policy P =ᵈ
      trial p d hash cyclic x policy m pk h nonce initial := by
  have law := monitored_original p d hash cyclic x policy m pk h nonce initial
  rw [← replay_law,Functor.map_map] at law
  exact law

theorem replay_reads {z : ReplayOutput × Log Raw} (hz : z ∈ support (challenge p x policy P)) :
    let u := attachReplay z
    readRecorded p d hash u.1 = u.2.1.map Prod.fst ∧
    (u.2.1 = none ↔ u.1.result.1 = none) ∧
    (u.2.1 = none → u.1.result.2 = initial ∧ u.2.2 = 0) := by
  apply monitored_reads p d hash cyclic x policy m pk h nonce initial
  rw [← replay_law,support_map]
  exact ⟨z,hz,rfl⟩


end DeviceBinding.SharpDate.Honest.Online
