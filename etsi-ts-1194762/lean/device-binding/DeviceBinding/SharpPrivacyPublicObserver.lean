-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyPublicInput
import DeviceBinding.SharpPrivacyAnchoredCostLive

/-! The issuer scalar is sampled by the external experiment, which
retains that scalar and the coin returned by the public simulator.
The direct and capped programs do not accept either secret as input.
The common-history experiment separately keeps its real signer data. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online

namespace PublicInput

variable {Raw Other : Type} (s s' : Scope) (R : Registration Raw) (Q : Registration Other)
    (K : Timeout.Kernel) (t : ℕ)

theorem coin_sampled [DecidableEq Address] :
    coinSimulated s R = (do
      let k ← Honest.Online.keys
      Prod.mk k <$> (atPoint s R (R.parameters k).issuer).direct) := rfl

theorem capped_sampled :
    Timeout.retained s R K t = (do
      let k ← Honest.Online.keys
      Prod.mk k <$> (atPoint s R (R.parameters k).issuer).capped K t) := rfl

/-- Two registration programs may use different record and policy
types. We compare only the simulator programs for the same public
experiments at sampled keys, without comparing real signing logs. -/
theorem equal_observers [DecidableEq Address]
    (eq : ∀ k, Same s s' (R.parameters k) (Q.parameters k)) :
    coinSimulated s R = coinSimulated s' Q ∧
    Timeout.retained s R K t = Timeout.retained s' Q K t := by
  have E (k : BLSScalarˣ) :
      atPoint s R (R.parameters k).issuer = atPoint s' Q (Q.parameters k).issuer :=
    input_eq s s' R Q _ _ (eq k)
  rw [coin_sampled,coin_sampled,capped_sampled,capped_sampled]
  constructor <;> exact bind_congr (fun k => by rw [E k])

/-- The two original issuer replies and ledger are held by the real
observer. Only the single proceed bit enters the simulation step. -/
theorem common_stage (k : BLSScalarˣ) (z : Common.Replies × Ledger Raw) :
    let p := R.parameters k
    Common.Capped.publishSim p (s.range p) s.hash R.cyclic k (R.policy p)
        (s.nonce p) (s.prior p) K t z =
      Prod.mk (Common.evidence p (s.range p) k (R.policy p) (s.prior p) z.1 z.2) <$>
        (atPoint s R p.issuer).after K t (Common.Capped.enabled z.1) := rfl

variable (index : Cover.Prepared.Metadata) (listing : Supplied.Listing)
    [DecidableEq Address]

/-- Supply a public metadata index and a public cache key listing
rule explicitly. Their coverage and correctness matter to the TV
bound, not to the identities here. -/
noncomputable def anchored (u : PublicInput) :
    ProbComp (BLSScalar × Option Published) :=
  u.capped (Supplied.Anchored.kernel index listing) t

theorem anchored_sampled :
    Timeout.retained s R (Supplied.Anchored.kernel index listing) t = (do
      let k ← Honest.Online.keys
      Prod.mk k <$> anchored t index listing (atPoint s R (R.parameters k).issuer)) := rfl

end PublicInput

end DeviceBinding.SharpDate.Privacy
