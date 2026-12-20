-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSMultiOriginal
import DeviceBinding.PSMultiRecords

/-! Real same-submission recovery. The intermediate authentication term is discharged separately using the public client. -/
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
variable (gen : Function.Surjective fun a : BLSScalar => a • base.val)
local notation "W" => world e base p gen
local notation "G" => (fun k => a.game (K k))
local notation "Q" => Multi.start e base p A a
local notation "attack" => (fun pk => issuerClient e base A q₂ P R (published p) (visibleNym p) pk a)
variable [Fintype N] (encode : N → Octets)
    (inj : Function.Injective encode)
    (hq₂ : ∀ st j, IsQueryBoundP (A.phase2 st j) (· matches .inr _) q₂)
local notation "wins" => Pair.Accepted U (PSDatePm.Config.binds P encode)

noncomputable def replay (N : Type) [Fintype N] (c : Port.Caps) (q : ℕ) : ℝ≥0∞ :=
  (3 * ↑(c.reads + 3*c.shows) : ℝ≥0∞) / Fintype.card N +
    ((q + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

include gen inj hq₂ in
theorem recover :
    Pr{let z ← retained e base p A q₂ a}[
      wins z.1.2.1 ∧ ¬ Recovered e base p encode z.1.2] ≤ replay N a.cap q₂ +
        (Pair.Service.authentication U A Q q₂ + Pair.Service.localLoss U A Q q₂) := by
  have H := records e base p A a gen
  have law := Pair.Service.recovery U A Q q₂ J Rel ((P).implements e)
    ((P).shape e) ((P).binds encode) (fun _ => 1) ((P).oneNonce encode inj)
    (TripleAttribution.ByIssuer.mult P R e) (ℓ := BbsDate.ell)
    (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩) (credential e p) (family e p) (wiring e p)
    (fun _ _ h => h) (fun _ _ _ h => h) (fun z hz => (H z hz).2.2.2)
    (a.cap.reads + 3*a.cap.shows) (fun z hz => (H z hz).1)
    (fun st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st j))
  refine le_trans (prEvent_mono _ _ _ ?_) (law.trans (le_of_eq ?_))
  · rintro z ⟨acc,bad⟩
    exact ⟨acc,fun ok => bad (decoded e base p encode acc ok)⟩
  · unfold replay
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [mul_comm (↑a.cap.reads + 3 * ↑a.cap.shows : ℝ≥0∞)]

end DeviceBinding.HonestShows.Multi
