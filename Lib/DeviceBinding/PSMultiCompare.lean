-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiScore
import DeviceBinding.PSMultiExposure
import DeviceBinding.PSMultiConditional

/-! Charge the actual exposure averaged over the issuer key. There is no charge per honest enrollment and no additional refusal term for PS. -/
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

theorem compare :
    Session.tv (scored e base p A q₂ a) (Pair.onlineTrial J attack) ≤
      exposure e base p A a gen := by
  let : MeasurableSpace (Key × Candidate × List Record) := ⊤
  refine (measureETVDist_comm _ _).trans_le ?_
  unfold scored Pair.onlineTrial exposure
  refine (Session.weighted (J).keyGen (J).keyGen _ _ _ ?_).trans_eq
    (by rw [Session.same,zero_add])
  intro k _
  exact (Independent.distance_map (attachKey k)
    ((simulateQ ((J).online k) (attack (K k))).run []) (score e base p A q₂ a k)).trans
    (conditional e base p A q₂ a gen k)

end DeviceBinding.HonestShows.Multi
