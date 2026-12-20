-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCapLaw

/-! Under coverage even a prior hit preserves the full observable
outcome of the honest one-call holder. Only the complete-run count
is clipped. The lemma compares the actual programs including both
stop branches and the sampled issuer's successful log. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 100000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)
    (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (m : Raw) (pk : BlsG1) (h : BLSScalar) (nonce : ProbComp PluginNonce) (initial : Table)
    [DecidableEq Address]

local notation "C" => capClient p policy d hash cyclic m pk h nonce initial
local notation "P" => replayClient p policy d hash cyclic m pk h nonce initial

theorem answer_clipped (e v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v) (prior : Table) :
    let response := (issue p x policy m pk e).map Entry.reply
    capAnswer p policy d hash cyclic m pk h nonce initial response prior =ᵈ
      (fun z => clipOutput z.2.1) <$>
        trackedAnswer p policy d hash cyclic m pk h nonce initial response prior := by
  dsimp only
  cases hs : issue p x policy m pk e with
  | none =>
    simp only [Option.map_none,capAnswer,trackedAnswer,map_pure]
    exact EvalDistEq.rfl
  | some a =>
    have req := request_eq p d x policy m pk h v setup ok
    obtain ⟨eq,ready⟩ := ready_of_issue p d x policy m pk h v setup ok e hs
    rw [eq] at ready
    simp only [Option.map_some,capAnswer,trackedAnswer,req,map_bind,Functor.map_map]
    apply EvalDistEq.bind_right
    intro n
    apply EvalDistEq.bind_right
    intro r
    have clipped := capture_clipped p x d hash cyclic initial n
      (credential h (pk,v) a.reply) r ready
    have paired := clipped.map (Prod.mk (some n))
    rw [Functor.map_map] at paired
    exact paired

theorem client_clipped (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v) :
    challenge p x policy C =ᵈ
      (fun z => (clipOutput z.1,z.2)) <$> challenge p x policy P := by
  rw [capClient,replayClient,report_law,report_law,map_bind]
  simp only [start,attempts,oneRequest,simulateQ_spec_query,phase,StateT.run,
    publicStep,bind_assoc,pure_bind,map_bind,map_pure,bind_map_left]
  apply EvalDistEq.bind_right
  intro e
  have law := (answer_clipped p x policy d hash cyclic m pk h nonce initial e v setup ok
    (fun _ => none)).map (fun y => (y,successful p x policy [((pk,m),e)]))
  rw [Functor.map_map] at law
  simp only [← map_eq_pure_bind]
  exact law

end DeviceBinding.SharpDate.Honest.Online
