-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapObserved
import DeviceBinding.TripleSwapReplay

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] [DecidableEq (PSDatePm.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)

    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (ready : (DatePm.Ordered.ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0)
local notation "P" => DatePm.Ordered.ps p
local notation "Y" => visibleNym p M
local notation "E" => (fun _ : PSDatePm.Address GT 6 2 1 => (none : Option FieldWord))

def Cover (prior : Finset (PSDatePm.Address GT 6 2 1)) : Prop :=
  ∀ pk i dg, (right p pk).Covers τ (pluginNonce p i) dg prior

/- Start from an empty-table whole BBS bound. The PS prior may be
occupied. The cover spans every digest before commitments are sampled. -/
include gen ready in
theorem priced (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Cover p τ prior)
    (aux : IssuerSample BlsG1) (ε ρ : ℝ≥0∞)
    (old : ∀ i, Session.tv (bObserver p M (pure i) e)
      (BbsDraw.model (bModel p (pure i) e (M 0) Y aux)) ≤ ε)
    (miss : ∀ i, Pr{let z ← bObserver p M (pure i) e}[project z = none] ≤ ρ) :
    Session.tv (observe p M draw e base τ)
      (simulate draw e base τ (published p) (M 0) Y) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (ε + ρ) := by
  refine observer p M draw e base τ _ fun k u i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := right p pk
  let w := C.toConfig.issuedHolder base M k u
  let q := pluginNonce p i
  let dg := digest p (M 0) Y C.context q
  obtain ⟨_,_,valid,ny⟩ := fresh p M e base k u ready
  have H := target C e w q dg p.cyclic base.val τ valid gen prior (h pk i)
  have hy : C.nym w = Y := ny
  unfold PSDatePm.Config.publish at H
  rw [hy] at H
  let J := after C e dg base.val τ ⟨pk,fun _ => M 0,q,Y⟩
  have result := transfer project _ _ (real P p.cyclic M q) (model P p.cyclic q Y)
    J (realPs p i M e base k u τ) (model P p.cyclic q Y >>= J)
    ε ρ ((prior.card : ℝ≥0∞) / blsOrder) 0 (old i)
    (observed p i M e) (modeled p i e (M 0) Y aux) (miss i) H (Session.same _).le
  rw [add_zero] at result
  exact result

include gen ready num in
theorem fromBbs (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Cover p τ prior) :
    Session.tv (observe p M draw e base τ)
      (simulate draw e base τ (published p) (M 0) Y) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  let aux : IssuerSample BlsG1 := ⟨⟨base.val,base.property⟩,p.x • base.val⟩
  have old (i : Nonce) : Session.tv (bObserver p M (pure i) e)
      (BbsDraw.model (bModel p (pure i) e (M 0) Y aux)) ≤ 0 := by
    let : MeasurableSpace (Option BReport) := ⊤
    rw [Session.tv,measureETVDist_congr (bObserved p M (pure i) e ready num aux rfl)
      EvalDistEq.rfl,measureETVDist_self]
  have result := priced p M draw e base τ gen ready prior h aux 0 fee old
    (fun i => absent p i M e ready num)
  rw [zero_add] at result
  exact result.trans (add_le_add le_rfl price)

include gen ready num in
theorem emptyTransfer :
    Session.tv (pObserver p M draw e base)
      (simulate draw e base E (published p) (M 0) Y) ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have H := fromBbs p M draw e base E gen ready num ∅ (fun _ _ _ _ _ h => nomatch h)
  rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at H
  exact H

end DeviceBinding.TripleProfile.Swap
