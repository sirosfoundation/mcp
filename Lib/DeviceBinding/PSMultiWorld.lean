-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiFixed
import DeviceBinding.PSMultiCache

/-! Discharge the shared service conditions on the specific PS installation. -/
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
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)

noncomputable def world (k : Key) : (port GT P).World where
  sign := MultiUser.Tree.reply J k
  present := display e p (PS.publicKey p.bp₂ k)
  mock := simulate e base (published p) (visibleNym p) (PS.publicKey p.bp₂ k)
  price _ q := price p (PS.publicKey p.bp₂ k) q.1 q.2
  small := CacheSize
  width := 3
  rate := (blsOrder : ℝ≥0∞)⁻¹
  mono _ _ _ a b := a.mono b
  read := single_read
  cell _ _ := fee p (PS.publicKey p.bp₂ k)
  wallet m hm := fixed e base p gen k m hm.2

end DeviceBinding.HonestShows.Multi
