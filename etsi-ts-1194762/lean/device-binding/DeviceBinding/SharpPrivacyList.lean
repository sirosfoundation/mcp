-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyFiltered
import DeviceBinding.SharpPrivacyPublic

/-! Public implementation of the reply set used by the one-call
timeout bound. Only knowledge of the relevant cache keys is needed.
Unclassified DATE keys stay in the set. The simulation always reads
from the actual, unfiltered table. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open Sampled Honest.Online Timeout
abbrev Listing := Parameters → Request → PluginNonce → Honest.Table → List Address

variable (index : Cover.Metadata) (listing : Listing)

def replies : Books := fun p d n start =>
  Cover.book start ((listing p d n start).filter (Cover.keep index d n))

variable {Raw : Type} (s : Scope) (R : Registration Raw) (m : ℕ)

def Enumerated : Prop :=
  ∀ p, R.Installed p → ∀ n ∈ support (s.nonce p),
    let keys := listing p (s.range p) n (s.prior p)
    Scoped.Listed (s.range p) n (s.prior p) index keys ∧
      (replies index listing p (s.range p) n (s.prior p)).card ≤ m

theorem sufficient (sound : Cover.Sound index) (listed : Enumerated index listing s R m) :
    Sufficient s R (replies index listing) m := by
  intro k p n hn
  obtain ⟨hit,size⟩ := listed _ (R.installed k) n hn
  exact ⟨size,Scoped.selected _ _ _ _ _ _ _ _ sound hit⟩

open Keyed.Live
variable [DecidableEq Address] (i : Inputs Raw)
local notation "K" => kernel (replies index listing)

/-- No simulator access to a credential, enrollment log or secret
issuer scalar. The outer timeout retains the sampled issuer and coin
in the joint comparison. This result counts trials, not bit operations. -/
theorem one_show (sound : Cover.Sound index) (listed : Enumerated index listing s R m)
    (ok : ∀ p, R.Installed p → good s R i p) (t : ℕ) :
    tv ((fun z => includeReal (verifier s R z)) <$>
        R.sampled (R.replayHolder (plan s i))) (retained s R K t) ≤ timeoutFee m t ∧
    tv (some <$> coinReal s R i) (simulate s R K t) ≤ timeoutFee m t := by
  have E := sufficient index listing s R m sound listed
  exact ⟨live s R i _ m t ok E,(registered s R i _ m t ok E).2⟩

end Supplied
end DeviceBinding.SharpDate.Privacy
