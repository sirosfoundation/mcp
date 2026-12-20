-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowGame
import Socket.Credential.ServiceSignature

/-! # Resource accounting for the credential-specific clients

Only the initial entitled stage is forwarded. Count the final phase
repetitions after an arbitrary simulated continuation and on the real
joint experiment. The bounds concern full final-phase runs, not time.
-/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open TripleAttribution.ByIssuer
open Pair.Service

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)] [SampleableType N]
    (M : Record) (A : Adv GT N) (a : Plan GT A.St)
    (q₂ : ℕ)
local notation "real" => (fun k => service e base p M k a)
local notation "sim" => mimic e base a (published p) (M 0) (visibleNym p M)
local notation "Q" => Pair.Service.start (U) A J real

local notation "client" => publicClient e base A a q₂ P R (published p) (M 0) (visibleNym p M)

theorem signing (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (pk : VectorKey) :
    IsQueryBoundP (client pk) (fun q => q.isRight = true) s :=
  Pair.Service.send_calls (U) A sim q₂ s hs pk

theorem repetitions :
    expRuns (retained e base p M A a q₂) ≤ (q₂ : ℝ≥0∞) + 4 ∧
    ∀ pk st t, expRuns (sim pk st t >>= Pair.Service.late (U) A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have hd := TripleAttribution.ByIssuer.mult P R e
  constructor
  · exact (Pair.Service.cost (U) A (Q) q₂ hd).trans (le_of_eq (by push_cast; ring))
  · intro pk st t
    exact (Pair.Service.continuation_cost (U) A sim q₂ hd pk st t).trans
      (le_of_eq (by push_cast; ring))

/- The expected charge uses the actual initial states and the real
credential drawn once for each history. -/
omit [SampleableType N] in
theorem exposure_eq :
    exposureCost e base p M A a =
      Session.average ((U).onlineStart J A) fun z =>
        charge e base p M z.1 a z.2.1 z.2.2.1 := by
  unfold exposureCost Pair.Service.start
  rw [Session.underBind]
  refine congrArg (Session.average _) ?_
  funext z
  obtain ⟨k,st,t,log⟩ := z
  dsimp only
  rw [Session.underMap]
  rfl

end DeviceBinding.HonestShows
