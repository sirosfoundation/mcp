-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiLive

/-! Replay and ordinary verification start with exactly the same private prefix. The final client receives its own state and the newly sampled nonce. -/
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

noncomputable def retained := Pair.Service.keep U A Q q₂
noncomputable def original := Pair.Service.ordinary (I := PS.scheme e (P).base 6) (B := History GT P n) A Q V

theorem original_law
    (hq₂ : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂) :
    (fun z => (z.1.1,z.1.2.1)) <$> retained e base p A q₂ a =ᵈ original e base p A a :=
  Pair.Service.to_ordinary U A Q q₂
    (fun st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st j))

theorem executions : expRuns (retained e base p A q₂ a) ≤ (q₂ : ℝ≥0∞) + 4 := by
  exact (Pair.Service.cost U A Q q₂ (TripleAttribution.ByIssuer.mult P R e)).trans
    (le_of_eq (by push_cast; ring))

end DeviceBinding.HonestShows.Multi
