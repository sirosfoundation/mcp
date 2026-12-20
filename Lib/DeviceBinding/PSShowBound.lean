-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowResources
import Socket.Credential.ServiceAttribution

/-! # PS attribution to an entitled vector after honest presentations

There is one PS signature advantage. The honest credential is never
requested from that signature challenger. The residual reports are
evaluated on the enlarged real game with its actual credential, observer
reads and refusal behavior. -/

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

noncomputable def bound (q₁ r b : ℕ) : ℝ≥0∞ :=
  (3 * ↑(q₁ + b + 3*r) : ℝ≥0∞) / Fintype.card N +
    ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
    (signatureCost e base p M A a q₂ + exposureCost e base p M A a + reports e base p M A a q₂)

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

/-- The scan is run against the entitled log, even if an honest
enrollment authenticates the same vector. The bound also applies to the
unfiltered acceptance event. -/
theorem entitled :
    Pr{let z ← retained e base p M A a q₂}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ cost := by
  have law := Pair.Service.attribution (U) A J real sim q₂ Rel ((P).implements e)
    ((P).shape e) ((P).binds encode) (fun _ => 1) ((P).oneNonce encode inj)
    (TripleAttribution.ByIssuer.mult P R e) (ℓ := BbsDate.ell)
    (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩) (credential e p) (family e p) (wiring e p)
    (fun _ _ h => h) (fun _ _ _ h => h) s hs q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp
      (hq₁ pk)) (q₁ + b + 3*r)
    (fun _ hz => start_size e base p M A a s q₁ r b ready capacity hs hq₁ hz)
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
    (fun k h => Session.Held.ledger (fee p (PS.publicKey p.bp₂ k)) h.2)
    (fun k st t sz => continuation e base p M k a st t ready gen q₁ sz)
  refine le_trans (prEvent_mono _ _ _ ?_) (law.trans (le_of_eq ?_))
  · rintro z ⟨acc,bad⟩
    exact ⟨acc,fun ok => bad (decoded e base p encode acc ok)⟩
  · unfold bound
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [mul_comm (↑q₁ + ↑b + 3 * ↑r : ℝ≥0∞)]
    rfl

end DeviceBinding.HonestShows
