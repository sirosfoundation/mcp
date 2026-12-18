-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeTwice
import DeviceBinding.SharpBridgeSchedule
import DeviceBinding.SharpBridgeStopMass

/-! A single worked application of the exact threshold law. The two
earlier DATE reads see a single cell. Each holder has a real signing call
with the same visible policy and its own raw record. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable [DecidableEq Address] (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32)
local notation "R" => PairTest.registration b
local notation "Regs" => (fun _ : Unit => PairTest.registration b)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "X" => PairTest.first b
local notation "Y" => PairTest.second b
local notation "F" => Warm.rules hash
local notation "L" => Profile.Lookups.Twice.path b hash old
local notation "Q" => Profile.Lookups.read L
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Q F
local notation "D" => tv (view R F X blank L) Sim
local notation "A" => (1 - Honest.fee)^3
variable (t : ℕ)
local notation "limit" => (some t)
local notation "V" => (fun i => strategy R F i blank L)
local notation "T" => (fun i => Sample.Setup.trial Draw Regs (V i) 3 limit)
local notation "W" => (fun i => Sample.Recorded.trials Draw Regs (V i) 3 limit)
local notation "U" => (fun z : ScoredTrace ℕ => observe F (inspect F (first z)))
local notation "Costs" => (fun i => Sample.Setup.charge Draw Regs (Sample.reporterAt (V i) 3 limit))

local notation "Rate" => (ite (3 ≤ t) ((A - D) * Replay.HonestRun.hitRate) 0)

structure Meter (i : Inputs ℕ) : Prop where
  setup : Checked b hash old limit i
  accept : Pr{let z ← T i}[verified F z] = A
  recovered : Pr{let z ← T i}[verified F z ∧ returnedFrame F z] = Rate
  frame_miss : Pr{let z ← T i}[Sample.FrameMiss z.1 (V i) z.2] = A - Rate
  raw_miss : Pr{let z ← T i}[Sample.Setup.RawMiss z.1 (V i) z.2] = A - Rate
  four : 0 < Pr{let z ← T i}[verified F z ∧ returnedFrame F z] ↔ 3 ≤ t
  reports : Costs i = 0
  refuse : Pr{let z ← W i}[z.2.1.1.2 = none] = Honest.fee
  guarded : Pr{let z ← W i}[marker z ∧ z.2.1.1.2.isSome] = (1 - A) - Honest.fee

theorem measure (i : Inputs ℕ) (which : i = X ∨ i = Y) : Meter b hash old t i := by
  have bound : ∀ p, (L p).length ≤ 2 := fun _ => le_rfl
  have size := fun p => (Profile.Lookups.Twice.distinct b hash old p).le
  have ok : Profile.admitted Regs (Profile.Prefix.scope F (fun _ => none)) i := by
    rcases which with rfl | rfl
    · exact (Profile.Example.covered b hash).1
    · exact (Profile.Example.covered b hash).2
  have test := twice_row b hash old limit i which
  have eq := test.client.distance.symm.trans test.contact
  have ex := exact_at R F i blank L ok 2 bound t
  rw [eq] at ex
  obtain ⟨accept,got,miss,none⟩ := ex
  refine ⟨test,accept,got,miss,?_,
    threshold R F i blank L ok 2 bound 1 size (by decide) t,none,
    refusal_mass R F i blank L limit ok,guard_mass R F i blank L limit 2 bound ok⟩
  have raw : Pr{let z ← T i}[Sample.Setup.RawMiss z.1 (V i) z.2] =
      Pr{let z ← T i}[Sample.FrameMiss z.1 (V i) z.2] +
        Sample.Setup.aliasMass (V i) Draw Regs 3 limit :=
    test.client.all.guarantees.recovery.raw
  rw [raw,test.raw,add_zero]
  exact miss

theorem witnessed :
    Meter b hash old t X ∧ Meter b hash old t Y ∧
    (U <$> W X =ᵈ U <$> W Y) ∧ 0 < D ∧ D ≤ NonceContact.fee32 1 :=
  ⟨measure b hash old t X (.inl rfl),measure b hash old t Y (.inr rfl),
    (two_holders b hash old limit).2.2⟩

end DeviceBinding.SharpDate.Bridge
