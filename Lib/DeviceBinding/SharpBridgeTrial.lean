-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeContract

/-! A canonical empty witness packet totalizes the interface. All original
comparisons apply to the scored execution itself, retaining the sampled key
and the actual cache and state until the observer projection. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


def blank : Packet := ⟨⟨0,0,0,0,0⟩,⟨0,0⟩,⟨0,fun _ => 0⟩,⟨0,[]⟩⟩

theorem blank_reject (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (x : BLSScalar) (words : Replay.Words) :
    ¬ Replay.Accepted p d n hash x (blank,words) :=
  stop_rejected p d n hash blank x words

abbrev ScoredTrace (Raw : Type) := Registration Raw ×
    Sample.Recorded.Full Raw Profile.Lookups.State Replay.Nonce32

def first {Raw : Type} (z : ScoredTrace Raw) : InputTrace Raw :=
  (z.1,z.2.1,Sample.forget z.2.2)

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

variable (limit : Option ℕ)
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 limit
local notation "Simple" => Sample.Setup.trial Draw Regs V 3 limit
local notation "Obs" => view R r i dummy path
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

theorem first_law : first <$> Whole =ᵈ Exp :=
  Sample.Recorded.joint Draw Regs V 3 limit (fun _ p _ => calls p R r i dummy)

theorem observer :
    (fun z => observe r (inspect r (first z))) <$> Whole =ᵈ Obs := by
  have E := (first_law R r i dummy path limit).map (fun z => observe r (inspect r z))
  rw [Functor.map_map] at E
  exact E

include ok in
theorem actual :
    (fun z => inspect r (first z)) <$> Whole =ᵈ strip <$> Runs := by
  have E := (first_law R r i dummy path limit).map (inspect r)
  rw [Functor.map_map] at E
  exact E.trans (one_original R r i dummy path ok).symm

include ok in
theorem trial_paid :
    Pr{let z ← Whole}[Sample.Recorded.contact z.1 V (first z).2] =
      Pr{let z ← Runs}[Profile.Prefix.contact r i z] := by
  have E := (first_law R r i dummy path limit).prEvent_eq
    (fun z => Sample.Recorded.contact z.1 V z.2)
  rw [prEvent_map] at E
  exact E.trans (honest_contact R r i dummy path ok)

end DeviceBinding.SharpDate.Bridge
