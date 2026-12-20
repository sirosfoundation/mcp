-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowReports
import DeviceBinding.PSShowCeiling

/-! # Six-scalar application with the registered 32-byte nonce

This version uses only public budgets for the exposure price. The
history-sensitive bound in afterShows can be smaller. No numerical
security is assigned to the remaining three reduction probabilities. -/

namespace DeviceBinding.HonestShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open DateComparison.Six (Challenge packed packed_injective)

open TripleAttribution.ByIssuer
open Pair.Service

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (p : Parameters)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "U" => TripleAttribution.ByIssuer.pair P R e
local notation "V" => TripleAttribution.ByIssuer.setting P R e
local notation "J" => PSDate.Config.signer (config p) e base
local notation "Rel" => PSDatePm.Config.relation P e

variable [DecidableEq (Address GT)]
    (M : Record) (A : Adv GT Challenge) (a : Plan GT A.St)
    (q₂ : ℕ)
local notation "real" => (fun k => service e base p M k a)
local notation "sim" => mimic e base a (published p) (M 0) (visibleNym p M)
local notation "Q" => Pair.Service.start (U) A J real

local notation "client" => publicClient e base A a q₂ P R (published p) (M 0) (visibleNym p M)

def finalNonce (i : Challenge) : Octets := (packed i).val

noncomputable def ceiling (q₁ r b : ℕ) : ℝ≥0∞ :=
  (3 * ↑(q₁ + b + 3*r) : ℝ≥0∞) / 2^256 +
    ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (signatureCost e base p M A a q₂ +
      ((r * (q₁ + b) + 3 * r.choose 2 : ℕ) : ℝ≥0∞) / blsOrder +
        (openingCost e base p M A a q₂ + dateCost e base p M A a q₂))

variable (s q₁ r b : ℕ)
    (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (capacity : Capacity a r b)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)

local notation "cost" => ceiling e base p M A a q₂ q₁ r b
local notation "wins" => Pair.Accepted (U) (PSDatePm.Config.binds P finalNonce)

include ready capacity hs hq₁ in
theorem bound_le : bound e base p M A a q₂ q₁ r b ≤ cost := by
  unfold bound ceiling
  rw [reports_eq,show Fintype.card Challenge = 2^256 from Fintype.card_fin _, Nat.cast_pow,
    Nat.cast_ofNat]
  exact add_le_add le_rfl (add_le_add (add_le_add le_rfl
    (exposure_le e base p M A a s q₁ r b ready capacity hs hq₁)) le_rfl)

include ready gen capacity hs hq₁ hq₂ in
theorem afterShows256 :
    Pr{let z ← retained e base p M A a q₂}[
      wins z.1.2.1 ∧ ¬ Recovered e base p finalNonce z.1.2] ≤ cost ∧
    Pr{let z ← original e base p M A a}[
      Fresh finalNonce z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤ cost := by
  have law := afterShows e base p M A a q₂ finalNonce s q₁ r b ready gen packed_injective
    capacity hs hq₁ hq₂
  have lim := bound_le e base p M A a q₂ s q₁ r b ready capacity hs hq₁
  exact ⟨law.2.2.1.trans lim,law.2.2.2.1.trans lim⟩

end DeviceBinding.HonestShows
