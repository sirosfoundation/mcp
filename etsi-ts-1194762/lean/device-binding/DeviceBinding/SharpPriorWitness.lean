-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorTransfer
import DeviceBinding.SharpPriorOneCell
import DeviceBinding.SharpPriorOnTouch

/-! One reachable DATE address suffices. For each stored reply, either choice has both a passing contact with incomplete replay and a separate successful first match in support. The exact issuer-view laws still agree. This is a functional example with related generators. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display)
variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)
    [DecidableEq Address]
local notation "S" => Privacy.Row.scope b hash m word
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "J" => Privacy.PairTest.second b
local notation "T" => sampleAudit S R I J
local notation "D" => tv (Privacy.Sampled.real S R I) (Privacy.Sampled.simulated S R)
local notation "L" => (1 - Honest.fee)
local notation "cover" => Privacy.Row.plans b hash m word

theorem one_read :
    (display <$> T false =ᵈ display <$> T true) ∧
    0 < D ∧ D ≤ (1 : ℝ≥0∞) / (2 ^ 256 * (blsOrder : ℝ≥0∞) ^ 3) ∧
    ∀ side,
      Pr{let z ← T side}[ReachedWith Passed z.1] = L ^ 4 ∧
      Pr{let z ← T side}[Touched hash z.1 ∧ ReachedWith Passed z.1 ∧ ¬ Complete z] = D * L ∧
      Pr{let z ← T side}[FirstMatch S R I J side z] =
        (L ^ 4 - D * L) * Replay.HonestRun.hitRate ∧
      (∃ z ∈ support (T side), Touched hash z.1 ∧ ReachedWith Passed z.1 ∧ ¬ Complete z) ∧
      (∃ z ∈ support (T side), FirstMatch S R I J side z) := by
  obtain ⟨ok,hm⟩ := Eligibility.all_keys S R I J cover
  obtain ⟨pos,upper,_⟩ := one_cell b hash m word
  obtain ⟨hp,lt⟩ := one_cell_scaled b hash m word
  refine ⟨choices S R I J ok,pos,upper,fun side => ?_⟩
  have yes := (rates S R I J ok side).2.1
  rw [hm,one_mul] at yes
  have touched := (contact_projection S R I J ok side).trans
    (extra_contact S R I J cover side)
  have matched := extra_rate S R I J cover side
  refine ⟨yes,touched,matched,?_,?_⟩
  · apply (prEvent_pos_iff _ _).mp
    exact lt_of_lt_of_eq hp touched.symm
  · apply (prEvent_pos_iff _ _).mp
    rw [matched]
    exact ENNReal.mul_pos (tsub_pos_iff_lt.mpr lt).ne' Replay.HonestRun.hitRate_pos.ne'

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
