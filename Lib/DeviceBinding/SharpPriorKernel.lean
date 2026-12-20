-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAuditPublic
import DeviceBinding.SharpBridgePublicTally
import DeviceBinding.SharpBridgeTally
import DeviceBinding.SharpPriorAudit

/-! A one-show audit with three additional runs permitted. The issuer
keeps the initial cache and the full observation. A missing packet
starts no replay. On release the count and completion bit are sampled
from the actual queries, prior entries and retained replies. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def fromResult (initial : Honest.Table) (y : Honest.Result) : ProbComp (ℕ × Bool) :=
  match Honest.retain p d n hash y with
  | none => pure (0,false)
  | some o => Bridge.tallyWith (some 3)
      (some (initial ∘ Replay.key p d n hash o.1)) (some o.2)

def appendStep (initial : Honest.Table) (z : Observation) :
    ProbComp (Observation × ℕ × Bool) :=
  Prod.mk z <$> fromResult p d n hash initial z.2

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address] (initial : Honest.Table)

theorem wallet_bit (x : BLSScalar) (ready : Honest.Ready p d w x) :
    auditStep <$> Common.Prior.audited p d n hash cyclic w initial =ᵈ
      (withFront p d n hash cyclic w initial >>= appendStep p d n hash initial) := by
  rw [Common.Prior.audited,withFront,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro r
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  by_cases go : Honest.keep p w r.t r.rho = true
  · have ok := Honest.eligible p d w x r ready go
    let bring (u : Replay.Decor × ℕ × Bool) : Observation × ℕ × Bool :=
      ((f,Honest.restore p d n hash initial u.1),u.2)
    have law := (Bridge.eligible_tally p d n hash cyclic w r initial x ok (some 3)).map bring
    rw [Functor.map_map,map_bind] at law
    simp only [Common.Prior.auditAt,ite_eq_left go,Functor.map_map,
      Honest.read_original p d n hash cyclic w r initial go,bind_map_left]
    refine law.trans ?_
    simp only [bind_assoc,pure_bind]
    refine OracleComp.EvalDistEq.bind_congr_of_support
      (Replay.original p d n hash initial (Replay.threeCalls p d n hash cyclic w r)) (fun o ho => ?_)
    have read := (Honest.restored_reads p d n hash cyclic w r initial go ho).2
    have same := congrArg (Replay.key p d n hash)
      (Replay.original_pass p d n hash cyclic w r initial x ok ho).2
    rw [Replay.respond_key] at same
    simp only [appendStep,fromResult,read,same,Bridge.tallyAt,Bridge.tallyWith,
      map_bind,map_pure]
    exact EvalDistEq.rfl
  · simp only [Common.Prior.auditAt,Honest.readPacket,ite_eq_right go,map_pure,pure_bind]
    simp only [auditStep,appendStep,fromResult,Honest.retain,Option.map_none,map_pure,returned]
    exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Privacy.SameDateShow.Prior
