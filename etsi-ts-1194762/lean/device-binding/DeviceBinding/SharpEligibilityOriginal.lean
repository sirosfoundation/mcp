-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityJoint
import DeviceBinding.SharpEligibilityExample
import DeviceBinding.SharpCommonSameHolder

/-! The original policy admits both example requests at just one issuer key. This checks both the exact unconditioned mass and the existence of a successful run. It is a functional example only. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display)
namespace Original

variable (b : Fixture.Basis) (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    [DecidableEq Address]
local notation "R" => Example.registration b
local notation "I" => Privacy.PairTest.first b
local notation "J" => Privacy.PairTest.second b
local notation "S" => Common.Test.scope hash nonce (fun _ _ => none)
local notation "T" => sampleAudit S R I J
local notation "m" => (Fintype.card BLSScalarˣ : ℝ≥0∞)⁻¹

theorem experiment :
    (display <$> T false =ᵈ display <$> T true) ∧
    ∀ side,
      Pr{let z ← T side}[ReachedWith Passed z.1] = m * (1 - fee) ^ 4 ∧
      Pr{let z ← T side}[FirstMatch S R I J side z] =
        m * ((1 - fee) ^ 4 * Replay.HonestRun.hitRate) ∧
      ∃ z ∈ support (T side), FirstMatch S R I J side z := by
  have law := joint S R I J (admitted b S (fun _ => rfl))
  refine ⟨law.2.1,fun side => ?_⟩
  obtain ⟨_,_,_,_,accepted,recovered,_,yes⟩ := law.2.2 side
  rw [← mass_exact b]
  exact ⟨accepted,recovered,yes.mpr (mass_strict b).1⟩

end Original

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
