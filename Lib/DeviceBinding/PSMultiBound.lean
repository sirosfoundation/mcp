-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiFresh
import DeviceBinding.PSMultiRecovery
import DeviceBinding.PSMultiReporter
import DeviceBinding.PSMultiProvider
import DeviceBinding.PSMultiReports

/-! Bound on the real unfiltered recovery miss, with explicit provider and local reports. No conditioning on freshness or success. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N] {n : ℕ}
    (A : Adv GT N) (q₂ : ℕ)
variable (a : Schedule GT (DatePm.Ordered.ps p) n A.St)
local notation "K" => PS.publicKey p.bp₂
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "W" => world e base p gen
local notation "G" => (fun k => a.game (K k))
local notation "Q" => Multi.start e base p A a
local notation "attack" => (fun pk => issuerClient e base A q₂ P R (published p) (visibleNym p) pk a)
variable [Fintype N] (encode : N → Octets)
    (inj : Function.Injective encode)
    (hq₂ : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂)
local notation "wins" => Pair.Accepted U (PSDatePm.Config.binds P encode)

noncomputable def risk : ℝ≥0∞ :=
  replay N a.cap q₂ +
    (signatureCost e base p A q₂ a + exposure e base p A a gen +
      (openingCost e base p A q₂ a + dateCost e base p A q₂ a))

include inj hq₂ in
theorem miss :
    Pr{let z ← retained e base p A q₂ a}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ risk e base p A q₂ a gen := by
  refine (recover e base p A q₂ a gen encode inj hq₂).trans ?_
  unfold risk
  rw [real_score,reports_eq]
  exact add_le_add le_rfl (add_le_add (provider e base p A q₂ a gen) le_rfl)

end DeviceBinding.HonestShows.Multi
