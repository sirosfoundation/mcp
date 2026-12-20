-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TripleSwapTransfer

/-! # Two overlapping predicates on one held credential

Keep the DATE and PM responses on the same opening tape. A genuine
mask refusal is a visible outcome, and a previous oracle hit is charged
once for the three tagged slots together. The credential is fixed. -/

namespace DeviceBinding.TripleProfile.Swap.Held
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record VectorKey)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (i : Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] [DecidableEq (PSDatePm.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)
    (k : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
local notation "K" => PS.publicKey p.bp₂ k
local notation "P" => DatePm.Ordered.ps p
local notation "Y" => visibleNym p M

def Covers (pk : VectorKey) (prior : Finset (PSDatePm.Address GT 6 2 1)) : Prop :=
  ∀ d, (right p pk).Covers τ (pluginNonce p i) d prior

theorem fixed_wallet (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (ready : (P).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Covers p i τ K prior) :
    Session.tv (realPs p i M e base k u τ)
      (simulated e base τ (published p) (M 0) Y K i) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  let aux : IssuerSample BlsG1 := ⟨⟨base.val,base.property⟩,p.x • base.val⟩
  have old : Session.tv (bObserver p M (pure i) e)
      (BbsDraw.model (bModel p (pure i) e (M 0) Y aux)) ≤ 0 := by
    let : MeasurableSpace (Option BReport) := ⊤
    rw [Session.tv,measureETVDist_congr (bObserved p M (pure i) e ready num aux rfl)
      EvalDistEq.rfl,measureETVDist_self]
  let C := right p K
  let w := C.toConfig.issuedHolder base M k u
  let q := pluginNonce p i
  let dg := digest p (M 0) Y C.context q
  obtain ⟨_,_,valid,ny⟩ := fresh p M e base k u ready
  have H := target C e w q dg p.cyclic base.val τ valid gen prior h
  have hy : C.nym w = Y := ny
  unfold PSDatePm.Config.publish at H
  rw [hy] at H
  let J := after C e dg base.val τ ⟨K,fun _ => M 0,q,Y⟩
  have result := transfer project _ _ (real P p.cyclic M q) (model P p.cyclic q Y)
    J (realPs p i M e base k u τ) (model P p.cyclic q Y >>= J)
    0 fee ((prior.card : ℝ≥0∞) / blsOrder) 0 old
    (observed p i M e) (modeled p i e (M 0) Y aux)
    (absent p i M e ready num) H (Session.same _).le
  rw [zero_add,add_zero] at result
  exact result.trans (add_le_add le_rfl price)

abbrev Delivery (GT : Type) :=
  TripleReplay.Result (PSDatePm.Address GT 6 2 1) (PSDatePm.Packet 6 2 1 2 BLSScalar) × Option Bool

/-- Keep the post-wallet snapshot and decision. Thread the verifier's cache. -/
def deliver (z : PSObservation GT) : Delivery GT × PTable GT :=
  ((z.2.2.1,z.2.2.2.1),z.2.2.2.2)

noncomputable def holder (w : PSDate.Holder 6 BLSScalar) : ProbComp (Delivery GT × PTable GT) :=
  let C := right p w.key
  let q := pluginNonce p i
  let dg := digest p (w.record 0) (C.nym w) C.context q
  deliver <$> (C.boundRead e w q dg p.cyclic τ >>= save e C w.key i)

noncomputable def ideal (pub : Public) (shown : BLSScalar) (nym : BlsG1) (pk : VectorKey) :
    ProbComp (Delivery GT × PTable GT) :=
  deliver <$> (simulated e base τ pub shown nym pk i >>= save e (pub.choose pk) pk i)

theorem fixed_report (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (ready : (P).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Covers p i τ K prior) :
    Session.tv (holder p i e τ ((right p K).toConfig.issuedHolder base M k u))
      (ideal i e base τ (published p) (M 0) Y K) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have H := fixed_wallet p M i e base τ k u gen ready num prior h
  let C := right p K
  let w := C.toConfig.issuedHolder base M k u
  have ny : C.nym w = Y := (fresh p M e base k u ready).2.2.2
  change Session.tv (deliver <$> (C.boundRead e w (pluginNonce p i)
    (digest p (M 0) (C.nym w) C.context (pluginNonce p i)) p.cyclic τ >>=
    save e C K i)) _ ≤ _
  rw [ny]
  exact (DateComparison.keep_cost _ _ deliver).trans
    ((Session.postprocess _ _ (save e C K i)).trans H)

end DeviceBinding.TripleProfile.Swap.Held
