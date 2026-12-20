-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpLiveFraming

/-! Lift the support test across both pre-read stops and the actual
signing interaction. The support statement also rules out all four kinds
of winning report on this particular honest output map. It makes no
assumption about the hardness of any provider game. -/

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type}
    (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (m : Raw) (pk : BlsG1)
    (h : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)
    [DecidableEq Address]

theorem monitored_accounted (v : BLSScalar) (setup : Setup p x)
    (ok : Admissible p d policy m pk h v)
    {z} (hz : z ∈ support (monitored p d hash cyclic x policy m pk h nonce start)) :
    Accounted p d hash x policy h z := by
  rw [monitored,support_map] at hz
  obtain ⟨y,hy,rfl⟩ := hz
  obtain ⟨e,⟨_,rfl⟩ | ⟨a,n,r,u,hit,_,_,hu,rfl⟩⟩ :=
    scored_support p d hash cyclic x policy m pk h nonce start hy
  · exact no_packet p d hash x policy h rfl rfl
  · obtain ⟨eq,ready⟩ := ready_of_issue p d x policy m pk h v setup ok e hit
    let w := credential h a.input a.reply
    have input : a.input = subject p w := by
      unfold w
      rw [eq,ok.point]
      rfl
    by_cases keepDraw : keep p w r.t r.rho = true
    · rw [Honest.capture,ite_eq_left keepDraw,support_map] at hu
      obtain ⟨z,hz,rfl⟩ := hu
      exact on_release p d hash x policy h n cyclic start a r
        (exact_entry p x policy m pk e hit).2 input keepDraw ready hz
    · rw [Honest.capture,ite_eq_right keepDraw,support_pure,Set.mem_singleton_iff] at hu
      subst u
      exact no_packet p d hash x policy h rfl rfl

variable (R : Registration Raw) (plan : Plan Raw)

/-- These tests use no private wallet tape. The issuer key and log are
retained by the challenger for scoring. -/
def LedgerFacts (z : Run Raw) : Prop :=
  let q := R.parameters z.1
  Accounted q (plan.range q) plan.hash z.1 (R.policy q) (plan.holder q)
    (attachReplay z.2)

def FrameRun (z : Run Raw) : Prop :=
  let q := R.parameters z.1
  OnFrame q (plan.range q) plan.hash z.1 (R.policy q) (attachReplay z.2)

omit [DecidableEq Address] in
theorem ledger_iff (z : Run Raw) (facts : LedgerFacts R plan z) :
    FrameRun R plan z ↔ ReturnedRun R plan z := facts.reader

theorem ledger_live (coverage : ∀ params, R.Installed params → R.Covered plan params)
    {z} (hz : z ∈ support (R.sampled (R.replayHolder plan))) :
    LedgerFacts R plan z := by
  rw [Registration.sampled,mem_support_bind_iff] at hz
  obtain ⟨key,_,step⟩ := hz
  rw [support_map] at step
  obtain ⟨y,hy,rfl⟩ := step
  let q := R.parameters key
  obtain ⟨val,hv⟩ := coverage _ (R.installed key)
  have sup : attachReplay y ∈ support (R.monitoredAt plan key) := by
    rw [← R.replay_at plan key,support_map]
    exact ⟨y,hy,rfl⟩
  exact monitored_accounted q (plan.range q) plan.hash R.cyclic key (R.policy q)
    (plan.raw q) (plan.point q) (plan.holder q) (plan.nonce q) (plan.prior q)
    val (R.setup key) hv sup

end DeviceBinding.SharpDate.Keyed.Live
