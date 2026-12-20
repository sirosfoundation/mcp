-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonRates
import DeviceBinding.SharpCommonSampleAudit
import DeviceBinding.SharpHonestSameDateRows
import DeviceBinding.SharpReplayRational

/-! Average the audit over the real issuer draw and specialize to two
holders sharing the same DATE. The audit always starts from the empty
table. The deliberately related bases in the fixture test the typed
equations and give no hardness guarantee. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Replay.HonestRun (hitRate hitRate_pos)
open Privacy.Sampled (Scope Inputs good)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

namespace Common

variable {Raw : Type} [DecidableEq Address]

theorem sampleAudit_rate (s : Scope) (R : Registration Raw) (l t : Inputs Raw)
    (admission : ∀ p, R.Installed p → good s R l p ∧ good s R t p) (side : Bool) :
    Pr{let z ← sampleAudit s R l t side}[Complete z] =
      (1 - fee) ^ 4 * hitRate := by
  rw [sampleAudit_law]
  apply average_audit
  intro k
  let q := R.parameters k
  obtain ⟨hl,ht⟩ := admission q (R.installed k)
  exact audit_rate q (s.range q) s.hash R.cyclic k (R.policy q)
    (holderAt l q) (holderAt t q) (s.nonce q) (R.setup k) hl ht side

end Common

namespace SameDate

variable (b : Fixture.Basis) (s : Scope) (hs : ∀ p, s.range p = Fixture.request)
    [DecidableEq Address] (side : Bool)
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "T" => Common.sampleAudit s R I (other b) side

include hs

theorem audit_rate :
    Pr{let z ← T}[Common.Complete z] = (1 - fee) ^ 4 * hitRate :=
  Common.sampleAudit_rate s R I (other b) (admitted b s hs) side

theorem audit_positive : 0 < Pr{let z ← T}[Common.Complete z] := by
  rw [audit_rate b s hs side]
  exact ENNReal.mul_pos Common.Test.nonzero.ne' hitRate_pos.ne'

theorem audit_witnessed : ∃ z ∈ support T, Common.Complete z :=
  (prEvent_pos_iff T Common.Complete).mp (audit_positive b s hs side)

end SameDate

end DeviceBinding.SharpDate.Honest.Online
