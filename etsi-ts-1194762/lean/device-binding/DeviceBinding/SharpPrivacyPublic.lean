-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyCost
import DeviceBinding.SharpPrivacyEligible
import DeviceBinding.SharpHonestTimeout
import DeviceBinding.SharpLiveEndpoint

/-! A capped public simulation for the original online experiment.
The supplier sees the public instance, nonce and previous cache and
must cover all relevant lookups. The timeout is additional to the
signing refusal and wallet guard failures, which are simulated as is. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open Sampled Honest.Online Timeout

abbrev Books := Parameters → Request → PluginNonce → Honest.Table → Finset FieldWord

noncomputable def kernel [DecidableEq Address] (find : Books) : Kernel :=
  fun t p d n hash cyclic start =>
    Supplied.limited p d n hash cyclic start (find p d n start) t

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    [DecidableEq Address] (find : Books) (m t : ℕ)
local notation "K" => kernel find
local notation "ε" => timeoutFee m t

omit [DecidableEq Address] in
def Sufficient : Prop :=
  ∀ k : BLSScalarˣ, let p := R.parameters k
    ∀ n ∈ support (s.nonce p),
    let b := find p (s.range p) n (s.prior p)
    b.card ≤ m ∧ Eligible p (s.range p) n s.hash R.cyclic (s.prior p) b

theorem close (enough : Sufficient s R find m) (k : BLSScalarˣ) :
    CloseAt s R K t ε k := by
  intro n hn w ready
  let p := R.parameters k
  let b := find p (s.range p) n (s.prior p)
  obtain ⟨le,eligible⟩ := enough k n hn
  have E := Scoped.event p (s.range p) n s.hash R.cyclic (s.prior p) b w k ready eligible
  have C := (retry_cost p (s.range p) n s.hash R.cyclic (s.prior p) b w k E).2.2 t
  let : MeasurableSpace (Option Full) := ⊤
  rw [tv,measureETVDist_comm]
  exact C.2.trans_le (timeout_mono le t)

variable (ok : ∀ p, R.Installed p → good s R i p)
    (enough : Sufficient s R find m)
include ok enough

theorem registered :
    tv (includeReal <$> coinReal s R i) (retained s R K t) ≤ ε ∧
    tv (some <$> coinReal s R i) (simulate s R K t) ≤ ε :=
  ⟨joint s R i K t ε ok (close s R find m t enough),
    sampled s R i K t ε ok (close s R find m t enough)⟩

open Keyed.Live

/-- Apply the same comparison to the retained original of the live
replay experiment. The private report and execution count are omitted. -/
theorem live :
    tv ((fun z => includeReal (verifier s R z)) <$>
        R.sampled (R.replayHolder (plan s i))) (retained s R K t) ≤ ε := by
  let : MeasurableSpace Retained := ⊤
  have E := (projected s R i).map includeReal
  rw [Functor.map_map] at E
  rw [tv,measureETVDist_congr E EvalDistEq.rfl]
  exact (registered s R i find m t ok enough).1

end Supplied
end DeviceBinding.SharpDate.Privacy
