-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiOriginal
import DeviceBinding.PSMultiPublic

/-! The single real extraction and the final issuer continuation each obey an expected bound. The latter holds pointwise even on a simulated history. -/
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
local notation "Q" => Multi.start e base p A a

theorem terminal (pk : VectorKey) (st : A.St) (t : PTable GT) :
    expRuns (Pair.Service.late U A q₂ (st,t)) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have H := Pair.Service.continuation_cost U A (fun _ x τ => pure (x,τ)) q₂
    (TripleAttribution.ByIssuer.mult P R e) pk st t
  rw [pure_bind] at H
  exact H.trans (le_of_eq (by push_cast; ring))

end DeviceBinding.HonestShows.Multi
