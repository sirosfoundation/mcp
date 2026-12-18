-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeOriginal
import DeviceBinding.SharpBridgeScoring
import DeviceBinding.SharpBridgeReleased
import DeviceBinding.SharpBridgeTransport

/-! On the totalized client the hit event in the recovery experiment
equals release with contact. No condition on acceptance is applied to
the experiment and dummy reads are still charged. -/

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

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

local notation "Hit" => Sample.Recorded.hits Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

theorem paired {z : InputTrace Raw} (hz : z ∈ support Exp) :
    let k := z.2.2.1
    let p := z.1.parameters k
    (Replay.Accepted p (r.range p) (Replay.nonce32 z.2.2.2.2.1) r.hash k z.2.2.2.2.2 ↔
      accepts r i (inspect r z)) ∧
    (Sample.Recorded.contact z.1 V z.2 ↔
      (accepts r i (inspect r z) ∧ contact r (inspect r z))) := by
  rw [Sample.Recorded.reference,Sample.Setup.joint,pure_bind,support_map] at hz
  obtain ⟨o,ho,rfl⟩ := hz
  exact scoring R r i dummy path o ho

include ok

theorem in_wallet {z : InputTrace Raw} (hz : z ∈ support Exp) :
    inspect r z ∈ support (strip <$> Runs) := by
  rw [support_eq_of_evalDistEq (one_original R r i dummy path ok),support_map]
  exact ⟨z,hz,rfl⟩

theorem hit_iff {z : InputTrace Raw} (hz : z ∈ support Exp) :
    Sample.Recorded.contact z.1 V z.2 ↔ contact r (inspect r z) := by
  rw [(paired R r i dummy path hz).2]
  exact and_iff_right_of_imp (mapped_contact_accepts Draw Regs Read r i ok
    (in_wallet R r i dummy path ok hz))

theorem hit_mass : Hit = Pr{let z ← Exp}[contact r (inspect r z)] :=
  prEvent_congr_of_support _ _ _ (fun _ hz => hit_iff R r i dummy path ok hz)

theorem honest_contact :
    Hit = Pr{let z ← Runs}[Profile.Prefix.contact r i z] :=
  (hit_mass R r i dummy path ok).trans
    (transport_contact Draw Regs Read r i Exp (inspect r) (one_original R r i dummy path ok))

theorem honest_acceptance :
    Pr{let z ← Exp}[
      let k := z.2.2.1
      let p := z.1.parameters k
      Replay.Accepted p (r.range p) (Replay.nonce32 z.2.2.2.2.1) r.hash k z.2.2.2.2.2] =
    Pr{let z ← Runs}[Profile.Prefix.accepts r i z] := by
  refine Eq.trans ?_ (transport_accepts Draw Regs Read r i Exp (inspect r)
    (one_original R r i dummy path ok))
  exact prEvent_congr_of_support _ _ _ (fun _ hz => (paired R r i dummy path hz).1)

end DeviceBinding.SharpDate.Bridge
