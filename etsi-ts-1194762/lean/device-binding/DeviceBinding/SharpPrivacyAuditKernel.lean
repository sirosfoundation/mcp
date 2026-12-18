-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyAuditShow
import DeviceBinding.SharpReplayFreshBit

/-! On a fresh table the ordinary public observation suffices to
sample the honest audit counter and a single sibling-return bit.
A rejected wallet draw starts no replay. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def returned : Option Replay.Saved → Bool
  | none => false
  | some u => u.2.isSome

theorem returned_iff {Raw : Type} (z : Common.AuditView Raw) :
    returned z.2.1 ↔ Common.Complete z := by
  cases h : z.2.1 <;> simp [returned,Common.Complete,h,Option.isSome_iff_ne_none]

def auditStep (z : Common.Audited) : Observation × ℕ × Bool :=
  (z.1,z.2.2,returned z.2.1)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def fromResult (y : Honest.Result) : ProbComp (ℕ × Bool) :=
  match Honest.retain p d n hash y with
  | none => pure (0,false)
  | some o => Prod.mk 4 <$> Replay.HonestRun.returnBit o.2

def appendStep (z : Observation) : ProbComp (Observation × ℕ × Bool) :=
  Prod.mk z <$> fromResult p d n hash z.2

variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))

private theorem restored (o : Replay.Decor) :
    fromResult p d n hash (Honest.restore p d n hash E o) =
      Prod.mk 4 <$> Replay.HonestRun.returnBit o.2 := by
  let q := Replay.key p d n hash o.1
  have law : Honest.total (Honest.updateThree E q o.2) ∘ q = o.2 := by
    funext j
    apply Honest.total_extends
    have inj : Function.Injective q := Replay.key_injective p d n hash o.1
    fin_cases j <;> simp [Honest.updateThree,inj.eq_iff]
  have read : Honest.retain p d n hash (Honest.restore p d n hash E o) = some o := by
    change some (o.1,Honest.total (Honest.updateThree E q o.2) ∘ q) = some o
    rw [law]
  rw [fromResult,read]

theorem wallet_bit (x : BLSScalar) (ready : Honest.Ready p d w x) :
    auditStep <$> Common.audited p d n hash cyclic w =ᵈ
      (withFront p d n hash cyclic w E >>= appendStep p d n hash) := by
  rw [Common.audited,withFront,map_bind,bind_assoc]
  apply EvalDistEq.bind_right
  intro r
  let f := front p d n hash (walletPoints p n w r.t r.rho)
  by_cases go : Honest.keep p w r.t r.rho = true
  · have ok := Honest.eligible p d w x r ready go
    let bring (u : Replay.Decor × ℕ × Bool) : Observation × ℕ × Bool :=
      ((f,Honest.restore p d n hash E u.1),u.2)
    have law := (Replay.HonestRun.fresh_joint p d n hash cyclic w r E x ok
      (fun _ => rfl)).map bring
    rw [Functor.map_map] at law
    simp only [Common.auditAt,ite_eq_left go,Functor.map_map,
      Honest.read_original p d n hash cyclic w r E go,bind_map_left]
    refine ((Replay.HonestRun.four_capped p d n hash cyclic w r x ok).map _).trans ?_
    refine law.trans ?_
    simp only [map_bind,map_pure,bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro o
    simp only [bring,appendStep,restored,Functor.map_map]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.rfl
  · simp only [Common.auditAt,Honest.readPacket,ite_eq_right go,map_pure,pure_bind]
    simp only [auditStep,appendStep,fromResult,Honest.retain,Option.map_none,map_pure,returned]
    exact EvalDistEq.rfl

end DeviceBinding.SharpDate.Privacy.SameDateShow
