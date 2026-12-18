-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayRowPositive
import DeviceBinding.SharpProfileApplication

/-! A fixed one-cell DATE prior. The strict one-show distance is to
the suppressing simulator. The second inequality below only multiplies
this price by the success factor of one additional signing call. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

open Socket.Credential Privacy

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)
    [DecidableEq Address]
local notation "S" => Row.scope b hash m word
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "D" => Session.tv (Sampled.real S R I) (Sampled.simulated S R)
local notation "L" => (1 - Honest.fee)

theorem one_cell :
    0 < D ∧ D ≤ (1 : ℝ≥0∞) / (2^256 * (blsOrder : ℝ≥0∞)^3) ∧ D < L^3 := by
  have cov := fun p hp => (Row.plans b hash m word p hp).1
  have upper := (Row.live_positive b hash m word).2
  rw [← Keyed.Live.contact_tv S R I cov] at upper
  have cap := Profile.Example.prior_below_acceptance
  rw [NonceContact.fee32,Nat.cast_one] at cap
  exact ⟨Row.positive b hash m word,upper,upper.trans_lt cap⟩

theorem one_cell_scaled : 0 < D * L ∧ D * L < L^4 := by
  obtain ⟨pos,_,lt⟩ := one_cell b hash m word
  have nz : L ≠ 0 := by
    intro eq
    rw [eq,zero_pow (by decide : (3:ℕ) ≠ 0)] at lt
    exact (lt_irrefl _ (pos.trans lt))
  have fin : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  refine ⟨ENNReal.mul_pos pos.ne' nz,?_⟩
  rw [pow_succ]
  exact ENNReal.mul_lt_mul_left nz fin lt

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
