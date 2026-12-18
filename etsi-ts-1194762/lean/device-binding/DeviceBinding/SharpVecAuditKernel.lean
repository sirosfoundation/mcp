-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAuditProjection
import DeviceBinding.SharpVecReplayTally
import DeviceBinding.SharpBridgePublicTally

/-! A one-show audit with three additional runs permitted. The issuer
keeps the initial cache and the full observation. A missing packet
starts no replay. On release the count and completion bit are sampled
from the actual queries, prior entries and retained replies. -/

namespace DeviceBinding.SharpVec.Privacy.Audit
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

def auditStep (z : Common.Audited L N D) : Observation L N D × ℕ × Bool :=
  (z.1,z.2.2,(z.2.1.bind Prod.snd).isSome)

def fromResult (initial : Honest.Table L N D) (y : Honest.Result L N D) : ProbComp (ℕ × Bool) :=
  match Honest.retain p n hash y with
  | none => pure (0,false)
  | some o => SharpDate.Bridge.tallyWith (some 3)
      (some (initial ∘ Replay.key p n hash o.1)) (some o.2)

def appendStep (initial : Honest.Table L N D) (z : Observation L N D) :
    ProbComp (Observation L N D × ℕ × Bool) :=
  Prod.mk z <$> fromResult p n hash initial z.2

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) [DecidableEq (Address L N D)] (initial : Honest.Table L N D)

theorem wallet_bit (x : BLSScalar) (ready : Honest.Ready p w x) :
    auditStep <$> Common.audited p n hash cyclic w initial =ᵈ
      (withFront p n hash cyclic w initial >>= appendStep p n hash initial) := by
  rw [Common.audited,withFront,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro r
  let f := prepared p n hash w r
  by_cases go : Honest.keep p w r.t r.rho = true
  · let bring (u : Replay.Decor L N D × ℕ × Bool) : Observation L N D × ℕ × Bool :=
      ((f,Honest.restore p n hash initial u.1),u.2)
    have law := (Bridge.eligible_tally p n hash cyclic w r initial x ready go).map bring
    rw [Functor.map_map,map_bind] at law
    simp only [Common.auditAt,ite_eq_left go,Functor.map_map,
      Honest.read_original p n hash cyclic w r initial go,bind_map_left]
    refine law.trans ?_
    simp only [bind_assoc,pure_bind]
    refine OracleComp.EvalDistEq.bind_congr_of_support
      (Replay.original p n hash initial (Replay.threeCalls p n hash cyclic w r)) (fun o ho => ?_)
    have read := (Honest.restored_reads p n hash cyclic w r initial go ho).2
    have same : Replay.key p n hash o.1 = queries p n hash cyclic w r := by
      rw [Replay.three_law,mem_support_bind_iff] at ho
      obtain ⟨z,_,mem⟩ := ho
      rw [support_pure,Set.mem_singleton_iff] at mem
      rw [mem]
      exact Replay.respond_key p n hash cyclic w r _
    simp only [appendStep,fromResult,read,same,Bridge.tallyAt,SharpDate.Bridge.tallyWith,
      map_bind,map_pure]
    exact EvalDistEq.rfl
  · simp only [Common.auditAt,Honest.readPacket,ite_eq_right go,map_pure,pure_bind]
    simp only [auditStep,appendStep,fromResult,Honest.retain,Option.map_none,map_pure]
    exact EvalDistEq.rfl

end DeviceBinding.SharpVec.Privacy.Audit
