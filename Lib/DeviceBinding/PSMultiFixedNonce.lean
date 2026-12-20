-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiClaims
import DeviceBinding.PSMultiCeiling

/-! The ordered six-field PS example and the original packed nonce domain. No numerical assumption on the provider, binding or DATE probabilities. -/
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

open DateComparison.Six (Challenge packed_injective)
variable (B : Adv GT Challenge) (sched : Schedule GT (DatePm.Ordered.ps p) n B.St)
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)

variable (hq : ∀ st j, IsQueryBoundP (B.phase2 st j) (· matches .inr _) q₂)
local notation "limit" => price256 e base p q₂ B sched
local notation "wins" => Pair.Accepted U (PSDatePm.Config.binds P finalNonce)

include gen hq in
theorem afterInterleaved256 :
    Pr{let z ← retained e base p B q₂ sched}[
      wins z.1.2.1 ∧ ¬ Recovered e base p finalNonce z.1.2] ≤ limit ∧
    Pr{let z ← original e base p B sched}[
      Fresh finalNonce z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤ limit := by
  have H := afterInterleaved e base p B q₂ sched gen finalNonce packed_injective hq
  have L := price256_le e base p q₂ B sched gen
  exact ⟨H.2.2.1.trans L,H.2.2.2.1.trans L⟩

end DeviceBinding.HonestShows.Multi
