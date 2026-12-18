-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeContract
import DeviceBinding.SharpPrivacyReadTwice

/-! Two genuine prior DATE calls, one occupied cell, one presentation.
The unfiltered original determines both verifier laws. The same positive
distance prices both contact events for the suppressing simulator.
A second comparison uses the public two-tag index and a trial cap. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable [DecidableEq Address] (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
    (firstDummy secondDummy : Packet)

local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "L" => Profile.Lookups.Twice.path b hash old
local notation "Q" => Profile.Lookups.read L
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Q F
local notation "First" => view R F X firstDummy L
local notation "Second" => view R F Y secondDummy L

theorem twice_privacy :
    let δ := tv First Sim
    (First =ᵈ Second) ∧ tv Second Sim = δ ∧
    Sample.Recorded.hits Draw Regs (strategy R F X firstDummy L) = δ ∧
    Sample.Recorded.hits Draw Regs (strategy R F Y secondDummy L) = δ ∧
    0 < δ ∧ δ ≤ NonceContact.fee32 1 := by
  let : MeasurableSpace
      ((List FieldWord × Honest.Table) × Registration ℕ × Profile.Visible) := ⊤
  have bound : ∀ p, (L p).length ≤ 2 := fun p => (Profile.Lookups.Twice.length b hash old p).le
  obtain ⟨left,right⟩ := Profile.Example.covered b hash
  have eq := equal_views Draw Regs F L X _ (inspect F) 2 bound left
    (one_original R F X firstDummy L left) Y _ (inspect F) right
    (one_original R F Y secondDummy L right)
  have both : tv Second Sim = tv First Sim :=
    measureETVDist_congr eq.symm EvalDistEq.rfl
  refine ⟨eq,both,hit_distance R F X firstDummy L left 2 bound,
    (hit_distance R F Y secondDummy L right 2 bound).trans both,?_⟩
  have real := view_law R F X firstDummy L left
  obtain ⟨positive,upper,_⟩ := Profile.Lookups.Twice.positive b hash old
  rw [tv,measureETVDist_congr real EvalDistEq.rfl]
  exact ⟨positive,upper⟩

local notation "H" => IssuerRow.exampleDigest b
local notation "Rules" => Warm.rules H
local notation "Path" => Profile.Lookups.Twice.path b H old
local notation "Book" => Profile.Lookups.Twice.metadata b old
local notation "Capped" => Profile.Lookups.simulate Draw Regs Rules Path Book
local notation "Lift" => Privacy.ReadList.embed

theorem twice_nonce (t : ℕ) :
    let ε := ((2 : ℝ≥0∞)^256)⁻¹ * (7/8 : ℝ≥0∞)^(t+1)
    tv (Lift <$> view R Rules X firstDummy Path) (Capped (t+1)) ≤ ε ∧
    tv (Lift <$> view R Rules Y secondDummy Path) (Capped (t+1)) ≤ ε := by
  let : MeasurableSpace (Privacy.ReadList.Output ℕ) := ⊤
  obtain ⟨left,right⟩ := Profile.Example.covered b H
  have x := (view_law R Rules X firstDummy Path left).map Lift
  have y := (view_law R Rules Y secondDummy Path right).map Lift
  exact ⟨(measureETVDist_congr x EvalDistEq.rfl).trans_le
      (Profile.Lookups.Twice.nonce_live b old X (Or.inl rfl) t),
    (measureETVDist_congr y EvalDistEq.rfl).trans_le
      (Profile.Lookups.Twice.nonce_live b old Y (Or.inr rfl) t)⟩

end DeviceBinding.SharpDate.Bridge
