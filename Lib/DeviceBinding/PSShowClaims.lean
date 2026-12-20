-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowBound

/-! # C1. Fresh acceptance after bounded adaptive prior shows

Use the real unconditioned distribution. A verifier nonce collision or
a copy of an earlier packet never counts as a fresh win. Entitlement is
to a signed vector under this issuer, not to an individual identity.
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

variable [Fintype N]

variable (encode : N → Octets)
    (s q₁ r b : ℕ)
    (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (inj : Function.Injective encode)
    (capacity : Capacity a r b)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)

local notation "cost" => bound e base p M A a q₂ q₁ r b
local notation "wins" => Pair.Accepted (U) (PSDatePm.Config.binds P encode)

include ready gen inj capacity hs hq₁ hq₂

/-- The selected error concerns the actual return, which is stronger
than absence of any entitled explanation of the original. -/
theorem fresh_recovery :
    Pr{let z ← retained e base p M A a q₂}[
      Fresh encode z.1.1 z.1.2.1 ∧ wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ cost :=
  (prEvent_mono _ _ _ (fun _ h => h.2)).trans
    (entitled e base p M A a q₂ encode s q₁ r b ready gen inj capacity hs hq₁ hq₂)

/-- Here the real observer, holder, public verifier and final prover
run without replay. Both the service history and prior log are retained. -/
theorem no_entitled_record :
    Pr{let z ← original e base p M A a}[
      Fresh encode z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤ cost := by
  rw [← (original_law e base p M A a q₂ hq₂).prEvent_eq,prEvent_map]
  refine le_trans (prEvent_mono _ _ _ ?_)
    (fresh_recovery e base p M A a q₂ encode s q₁ r b ready gen inj capacity hs hq₁ hq₂)
  rintro z ⟨fresh,ok,no⟩
  exact ⟨fresh,ok,fun good => no (explains e base p good)⟩

/-- One complete result, including the unfiltered recovery bound. -/
theorem afterShows :
    ((fun z => (z.1.1,z.1.2.1)) <$> retained e base p M A a q₂ =ᵈ original e base p M A a) ∧
    (∀ z ∈ support (original e base p M A a),
      z.1.1 = [M] ∧ ∀ m ∈ z.2.2.1, Pair.ReplayRecord.Issued (U) J z.2.1 m) ∧
    Pr{let z ← retained e base p M A a q₂}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ cost ∧
    Pr{let z ← original e base p M A a}[
      Fresh encode z.1 z.2 ∧ wins z.2 ∧ ¬ Explains e base p z.2] ≤ cost ∧
    (∀ pk, IsQueryBoundP (client pk) (fun q => q.isRight = true) s) ∧
    expRuns (retained e base p M A a q₂) ≤ (q₂ : ℝ≥0∞) + 4 ∧
    ∀ pk st t, expRuns (sim pk st t >>= Pair.Service.late (U) A q₂) ≤ (q₂ : ℝ≥0∞) + 4 :=
  ⟨original_law e base p M A a q₂ hq₂,
   fun _ hz => separate e base p M A a ready hz,
   entitled e base p M A a q₂ encode s q₁ r b ready gen inj capacity hs hq₁ hq₂,
   no_entitled_record e base p M A a q₂ encode s q₁ r b ready gen inj capacity hs hq₁ hq₂,
   signing e base p M A a q₂ s hs,
   repetitions e base p M A a q₂⟩

end DeviceBinding.HonestShows
