-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeTrial
import DeviceBinding.SharpBridgeTwicePrivacy

/-! The installed holder examples need no arbitrary fallback, successful
credential or presentation tape supplied in advance. The two early DATE
calls address one cell. The procedure observes the live signing reply. -/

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
variable (limit : Option ℕ)
local notation "V" => (fun i => strategy R F i blank L)
local notation "T" => (fun i => Sample.Setup.trial Draw Regs (V i) 3 limit)
local notation "W" => (fun i => Sample.Recorded.trials Draw Regs (V i) 3 limit)
local notation "U" => (fun z : ScoredTrace ℕ => observe F (inspect F (first z)))
local notation "Costs" => (fun i => Sample.Setup.charge Draw Regs (Sample.reporterAt (V i) 3 limit))

structure Checked (i : Inputs ℕ) : Prop where
  client : Installed R F i blank L 2 1 limit
  raw : Sample.Setup.aliasMass (V i) Draw Regs 3 limit = 0
  contact : Sample.Recorded.hits Draw Regs (V i) = D
  error : Pr{let z ← T i}[Sample.Setup.RawMiss z.1 (V i) z.2] ≤
    D + Sample.Recorded.penalty 3 limit + Costs i

theorem twice_row (i : Inputs ℕ) (which : i = X ∨ i = Y) : Checked b hash old limit i := by
  obtain ⟨left,right⟩ := Profile.Example.covered b hash
  have ok : Profile.admitted Regs (Profile.Prefix.scope F (fun _ => none)) i := by
    rcases which with rfl | rfl
    · exact left
    · exact right
  have live := installed R F i blank L ok 2 1 limit
    (fun p => (Profile.Lookups.Twice.length b hash old p).le)
    (fun p => (Profile.Lookups.Twice.distinct b hash old p).le)
  have noAlias : Sample.Setup.aliasMass (V i) Draw Regs 3 limit = 0 :=
    PairTest.alias_zero _ Draw (fun _ => b) 3 limit
  obtain ⟨_,_,h₁,h₂,_⟩ := twice_privacy b hash old blank blank
  have h : Sample.Recorded.hits Draw Regs (V i) = D := by
    rcases which with rfl | rfl
    · exact h₁
    · exact h₂
  refine ⟨live,noAlias,h,?_⟩
  have raw : Pr{let z ← T i}[Sample.Setup.RawMiss z.1 (V i) z.2] =
      Pr{let z ← T i}[Sample.FrameMiss z.1 (V i) z.2] +
        Sample.Setup.aliasMass (V i) Draw Regs 3 limit :=
    live.all.guarantees.recovery.raw
  rw [raw,noAlias,add_zero,← h]
  exact live.security.missed

theorem two_holders :
    Checked b hash old limit X ∧ Checked b hash old limit Y ∧
    (U <$> W X =ᵈ U <$> W Y) ∧
    0 < D ∧ D ≤ NonceContact.fee32 1 := by
  obtain ⟨eq,_,_,_,pos,size⟩ := twice_privacy b hash old blank blank
  exact ⟨twice_row b hash old limit X (.inl rfl), twice_row b hash old limit Y (.inr rfl),
    (observer R F X blank L limit).trans
      (eq.trans (observer R F Y blank L limit).symm),pos,size⟩

end DeviceBinding.SharpDate.Bridge
