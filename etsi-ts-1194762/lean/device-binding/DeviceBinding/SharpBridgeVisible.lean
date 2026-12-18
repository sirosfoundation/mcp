-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeFourCost
import DeviceBinding.SharpBridgeStopMass

/-! Add the actual run count to the retained verifier observation
for the three-sibling cap. The prediction uses only packet release.
Prior contact is decidable from the public request, nonce, packet,
digest rule and initial table. Neither test reads the signing log. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
abbrev Ordinary (Raw : Type) :=
  (List FieldWord × Honest.Table) × Registration Raw × Profile.Visible

def releaseBit (v : Ordinary Raw) : Bool := v.2.2.2.2.outcome.2.1.1.isSome

def contactBit (hash : Digest) (v : Ordinary Raw) : Bool :=
  let a := v.2.2.2.2
  match a.outcome.1, a.outcome.2.1.1 with
  | some n, some o =>
    decide (∃ j : Fin 3, (v.1.2 (Honest.readQueries a.params a.request n hash o j)).isSome)
  | _, _ => false

def predict (v : Ordinary Raw) : Ordinary Raw × ℕ := (v, if releaseBit v then 4 else 1)

theorem release_observe (r : Profile.Rules) (a : Original (List FieldWord) Raw) :
    releaseBit (observe r a) = a.2.2.2.result.1.isSome := rfl

theorem contact_observe (r : Profile.Rules) (a : Original (List FieldWord) Raw) :
    contactBit r.hash (observe r a) ↔ contact r a := by
  let k := a.2.2.1
  let p := a.2.1.parameters k
  let pub := Privacy.view p (r.range p) r.hash k a.2.2.2
  refine Iff.trans ?_ (readContact_iff p (r.range p) r.hash a.1.2 k a.2.2.2).symm
  unfold contactBit
  dsimp only
  change (match pub.1, pub.2.1.1 with
    | some n, some o =>
      decide (∃ j : Fin 3, (a.1.2 (Honest.readQueries p (r.range p) n r.hash o j)).isSome)
    | _, _ => false) = true ↔ Privacy.Exact.contact p (r.range p) r.hash a.1.2 pub
  cases h : pub.1 <;> cases u : pub.2.1.1 <;>
    simp [Privacy.Exact.contact,Privacy.Occupied,h,u]

variable [DecidableEq Address]

noncomputable def counted (r : Profile.Rules) (z : ScoredTrace Raw) : Ordinary Raw × ℕ :=
  (observe r (inspect r (first z)), z.2.2.2)

variable (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3 (some 3)
local notation "Obs" => (fun z : ScoredTrace Raw => observe r (inspect r (first z)))

theorem contact_monitor (z : ScoredTrace Raw) :
    contactBit r.hash (Obs z) ↔ Profile.Prefix.contact r i (monitor r z) := by
  rw [contact_observe,← monitor_original,contact_strip]

theorem release_recorded {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    releaseBit (Obs z) ↔ live z.2.2.1.2.2.2.1.1 := by
  rw [release_observe,← monitor_original]
  exact release_live R r i dummy path (some 3) hz

variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
include ok

theorem contact_recorded {z : ScoredTrace Raw} (hz : z ∈ support Whole) :
    contactBit r.hash (Obs z) ↔ Sample.Recorded.contact z.1 V (first z).2 := by
  have hf : first z ∈ support Exp := by
    rw [← support_eq_of_evalDistEq (first_law R r i dummy path (some 3)),support_map]
    exact ⟨z,hz,rfl⟩
  exact (contact_observe r (inspect r (first z))).trans
    (hit_iff R r i dummy path ok hf).symm

theorem off_contact {z : ScoredTrace Raw} (hz : z ∈ support Whole)
    (cold : ¬ contactBit r.hash (Obs z)) : counted r z = predict (Obs z) := by
  apply Prod.ext
  · rfl
  change z.2.2.2 = if releaseBit (Obs z) then 4 else 1
  split
  · rename_i yes
    have act := (release_iff Draw Regs Read r i ok (on_path R r i dummy path hz)).mp
      (by rw [monitor_original,← release_observe]; exact yes)
    exact recorded_four R r i dummy path ok hz ((accepts_strip r i _).mp act)
      (mt (contact_monitor r i z).mpr cold)
  · rename_i no
    exact (inactive_charge R r i dummy path (some 3) hz
      (mt (release_recorded R r i dummy path hz).mpr no)).1

end DeviceBinding.SharpDate.Bridge
