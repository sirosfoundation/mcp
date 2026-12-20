-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiBound
import DeviceBinding.PSShowFixed

/-! The existing registered 32-byte nonce encoding and a ceiling depending only on public call budgets. -/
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

noncomputable def price256 : ℝ≥0∞ :=
  (3 * ↑(sched.cap.reads + 3*sched.cap.shows) : ℝ≥0∞) / 2^256 +
  ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
  (signatureCost e base p B q₂ sched + Ceiling sched.cap +
    (openingCost e base p B q₂ sched + dateCost e base p B q₂ sched))

theorem price256_le : risk e base p B q₂ sched gen ≤ price256 e base p q₂ B sched := by
  unfold risk replay price256
  rw [show Fintype.card Challenge = 2^256 from Fintype.card_fin _, Nat.cast_pow,Nat.cast_ofNat]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (ceiling e base p B sched gen)) le_rfl)

end DeviceBinding.HonestShows.Multi
