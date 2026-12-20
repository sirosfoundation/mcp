-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiPort
import DeviceBinding.PSShowLedger

/-! A prior read or an earlier presentation can affect the actual next query. Charge the relevant cells before drawing the fresh tape. -/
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

omit [DecidableEq (Address GT)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem fee (pk : VectorKey) (i : Nonce) (t : PTable GT) (b : ℕ) (size : CacheSize t b) :
    price p pk i t ≤ (b : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  exact HonestShows.fee_le p pk (some i) t b size

end DeviceBinding.HonestShows.Multi
