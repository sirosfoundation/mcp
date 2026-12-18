-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeCoin
import DeviceBinding.SharpBridgeCapped
import DeviceBinding.SharpBridgeView

/-! The sampled issuer, complete ordered prefix, successful log, wallet nonce,
release and actual final cache agree on the unfiltered original marginal.
The stopped honest replay and the general-purpose replay remain distinct. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address] (k : BLSScalarˣ)
    (words : List FieldWord) (prior : Honest.Table)
local notation "p" => R.parameters k
local notation "d" => r.range (p)
local notation "l" => R.policy (p)
local notation "m" => i.raw (p)
local notation "pk" => i.point (p)
local notation "h" => i.holder (p)
local notation "N" => (Replay.nonce32 <$> ($ᵗ Replay.Nonce32))
local notation "T" => Honest.trial (p) (d) r.hash R.cyclic k (l) (m) (pk) (h) N prior
local notation "U" => (fun t : Honest.Trial Raw => ((words,prior),R,k,t))

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

theorem sign_law :
    U <$> T =ᵈ inspect r <$> (do
      let e ← $ᵗ BLSScalar
      post R r i dummy k words prior (issue (p) k (l) (m) (pk) e)) := by
  unfold Honest.trial
  rw [map_bind,map_bind]
  apply EvalDistEq.bind_right
  intro e
  exact (coin R r i dummy k words prior e).symm

theorem at_key (ok : R.Covered (plan (Profile.Prefix.scope r prior) i) (p)) :
    let a := (words,prior)
    let prog := R.cappedHolder (plan (Profile.Prefix.scope r prior) i)
    (fun z => strip (a,R,k,z)) <$> challenge (p) k (l) prog =ᵈ
      inspect r <$> (do
        let e ← $ᵗ BLSScalar
        post R r i dummy k words prior (issue (p) k (l) (m) (pk) e)) := by
  have E := (capped_original R (plan (Profile.Prefix.scope r prior) i) k ok).map U
  rw [Functor.map_map] at E
  exact E.trans (sign_law R r i dummy k words prior)

theorem one_original (ok : Profile.admitted Regs Init i) :
    strip <$> Runs =ᵈ inspect r <$> Exp := by
  simp only [Profile.AfterKey.runs, Profile.AfterKey.after, Sample.Recorded.reference,
    Sample.Setup.joint, Sample.Recorded.plain, pure_bind, map_bind, Functor.map_map]
  apply EvalDistEq.bind_right
  intro key
  let P := R.parameters key
  have startEq := Honest.Online.ReadList.start_law path (Profile.Lookups.request i)
      P (key : BLSScalar) (R.policy P)
  change start P key (R.policy P) (V).client = _ at startEq
  rw [Sample.Recorded.originalAt,startEq,bind_assoc,map_bind]
  apply EvalDistEq.bind_right
  rintro ⟨answers,σ⟩
  have E := at_key R r i dummy key answers σ (ok () _ (R.installed key))
  simp only [post,map_bind,Functor.map_map] at E
  simp only [bind_assoc, pure_bind, map_bind,Functor.map_map]
  exact E

end DeviceBinding.SharpDate.Bridge
