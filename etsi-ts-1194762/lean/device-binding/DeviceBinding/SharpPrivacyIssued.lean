-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyLivePrice
import DeviceBinding.SharpPrivacyDyadic
import DeviceBinding.SharpHonestCommonTimeout

/-! A concrete number of public simulation trials for a given accuracy.
In the common-history game both choices include both genuine signing
attempts. Only the presentation is simulated. The cap bounds attempts
after issuance and implies no running-time claim for an attempt. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open Sampled Honest.Online Timeout Keyed.Live

variable (index : Cover.Metadata) (listing : Listing)
    {Raw : Type} (s : Scope) (R : Registration Raw) (m k : ℕ)
    (sound : Cover.Sound index) (listed : Enumerated index listing s R m)
    [DecidableEq Address] (i j : Inputs Raw)

local notation "K" => kernel (replies index listing)
local notation "T" => (m + 1)^3 * k
local notation "E" => ((2 : ℝ≥0∞)^k)⁻¹
include sound listed

theorem single (ok : ∀ p, R.Installed p → good s R i p) :
    tv ((fun z => includeReal (verifier s R z)) <$>
        R.sampled (R.replayHolder (plan s i))) (retained s R K T) ≤ E :=
  (one_show index listing s R m i sound listed ok T).1.trans (timeout_dyadic m k)

/-- One common simulator for either presenter. It has no side argument.
Refusal and outer timeout are distinguished from an honest wallet abort. -/
theorem known_rows (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p) :
    (Common.sampled s R i j false =ᵈ Common.sampled s R i j true) ∧
    ∀ side, tv (Common.Capped.embed <$> Common.sampled s R i j side)
      (Common.Capped.simulate s R i j K T) ≤ E := by
  have ctx := sufficient index listing s R m sound listed
  refine ⟨Common.sampled_privacy s R i j admission,fun side => ?_⟩
  exact (Common.Capped.bound s R i j side K T (timeoutFee m T) admission
    (close s R _ m T ctx)).trans (timeout_dyadic m k)

end Supplied
end DeviceBinding.SharpDate.Privacy
