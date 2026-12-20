-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileLedger
import DeviceBinding.SharpReplayThreshold

/-! Strict separation for a real randomized issuer and holder. The
positive miss probability comes from the actual scalar projection
even when all cells are fresh. This distinguishes failure of this
reader from unsupported acceptance, without approximating either. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Replay.HonestRun SharedShaXmd

theorem hitRate_lt_one : hitRate < 1 := by
  have num : pairNum (2^384) bbsScalarOrder < pairDen (2^384) := by decide
  have pos : (pairDen (2^384) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show pairDen (2^384) ≠ 0 by decide)
  have simple : (pairNum (2^384) bbsScalarOrder : ℝ≥0∞) /
      (pairDen (2^384) : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (Or.inl pos) (Or.inl (ENNReal.natCast_ne_top _)),one_mul]
    exact Nat.cast_lt.mpr num
  rw [hitRate_closed]
  exact pow_lt_one₀ (by positivity) simple (by decide)

variable {Raw : Type} (s : Scope) (i : Inputs Raw)
    (X : ProbComp (Trace Raw)) (D : ℝ≥0∞)
local notation "A" => (1 - Honest.fee)^3
local notation "price" => (A - D) * hitRate

theorem honest_gap (clear : D < A)
    (law : Accounting s i X price) :
    Pr{let z ← X}[lacksRow s i z ∨ reportsWin s i z] <
      Pr{let z ← X}[accepted s i z ∧ ¬ framed s i z] ∧
    Pr{let z ← X}[accepted s i z ∧ ¬ framed s i z] < A ∧
    0 < Pr{let z ← X}[accepted s i z ∧ framed s i z] := by
  have finite : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (pow_le_one₀ bot_le tsub_le_self)
  have paid : 0 < A - D := tsub_pos_of_lt clear
  have yes : 0 < price := ENNReal.mul_pos paid.ne' hitRate_pos.ne'
  have small : price < A := by
    have eq := ENNReal.mul_lt_mul_left paid.ne'
      (ne_top_of_le_ne_top finite tsub_le_self) hitRate_lt_one
    rw [one_mul,mul_comm] at eq
    exact eq.trans_le tsub_le_self
  rw [law.no_exception,law.missed,law.success]
  exact ⟨tsub_pos_of_lt small,ENNReal.sub_lt_self finite (lt_of_le_of_lt bot_le clear).ne' yes.ne',yes⟩

end DeviceBinding.SharpDate.Profile
