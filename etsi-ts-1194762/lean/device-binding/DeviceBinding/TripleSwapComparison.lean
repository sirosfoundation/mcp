-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapHits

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


variable (U : Record) (other : (DatePm.Ordered.ps p).Ready U) (numU : Bm p.gen p.domain U ≠ 0)
  (shown : M 0 = U 0) (nym : visibleNym p M = visibleNym p U)

omit [DecidableEq (PSDatePm.Address GT 6 2 1)] in
include e ready num other numU shown nym in
theorem pairFront (i : Nonce) :
    Session.tv (real P p.cyclic M (pluginNonce p i)) (real P p.cyclic U (pluginNonce p i))
      ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  let aux : IssuerSample BlsG1 := ⟨⟨Bm p.gen p.domain M,num⟩,p.x • Bm p.gen p.domain M⟩
  have H := bObserved p M (pure i) e ready num aux rfl
  rw [shown,nym] at H
  have K := H.trans (bObserved p U (pure i) e other numU aux rfl).symm
  have eq : Session.tv (bObserver p M (pure i) e) (bObserver p U (pure i) e) ≤ 0 := by
    let : MeasurableSpace (Option BReport) := ⊤
    rw [Session.tv,measureETVDist_congr K EvalDistEq.rfl,measureETVDist_self]
  have F := unmask project _ _ _ _ 0 fee eq (observed p i M e) (observed p i U e)
    (absent p i M e ready num)
  rw [zero_add] at F
  exact F.trans price

include gen ready num other numU shown nym in
theorem twoReal (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Cover p τ prior) :
    Session.tv (observe p M draw e base τ) (observe p U draw e base τ)
      ≤ (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  simp only [observe,signPs,map_bind,Functor.map_map]
  refine DateComparison.mix_cost _ _ _ _ fun k => ?_
  refine DateComparison.mix_cost _ _ _ _ fun u => ?_
  refine DateComparison.mix_cost _ _ _ _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := right p pk
  let w := C.toConfig.issuedHolder base M k u
  let v := C.toConfig.issuedHolder base U k u
  let q := pluginNonce p i
  let dg := digest p (M 0) Y C.context q
  obtain ⟨_,_,a,ya⟩ := fresh p M e base k u ready
  obtain ⟨_,_,b,yb⟩ := fresh p U e base k u other
  have same : C.publish w q = C.publish v q := by
    have H : C.nym w = Y := ya
    have J : C.nym v = visibleNym p U := yb
    have d : w.record ∘ C.rev = v.record ∘ C.rev := by
      funext j
      fin_cases j
      exact shown
    unfold PSDatePm.Config.publish
    rw [H,J,nym,d]
    rfl
  have F := oneHit C e w q dg p.cyclic base.val τ v a b gen same prior (h pk i)
    _ (pairFront p M e ready num U other numU shown nym i)
  have Z := (Session.postprocess _ _ (save e C pk i)).trans F
  rw [← shown,← nym]
  simp only [TripleReplay.recorded,TripleReplay.ps,map_bind,map_pure,bind_map_left]
  exact Z

include gen in
theorem differingDates (prior : Finset (PSDatePm.Address GT 6 2 1)) (h : Cover p τ prior) :
    ∃ m v : Record, m 0 = v 0 ∧ m 1 ≠ v 1 ∧ visibleNym p m = visibleNym p v ∧
      (P).Ready m ∧ (P).Ready v ∧ Bm p.gen p.domain m ≠ 0 ∧ Bm p.gen p.domain v ≠ 0 ∧
      Session.tv (observe p m draw e base τ) (observe p v draw e base τ) ≤
        (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  obtain ⟨m,v,x,diff,r,s,nz,nv,eq⟩ := DatePm.Ordered.twoFeasible p
  have ny : visibleNym p m = visibleNym p v :=
    (polynomial p (0,0) m).symm.trans (eq.trans (polynomial p (0,0) v))
  exact ⟨m,v,x,diff,ny,r,s,nz,nv,twoReal p m draw e base τ gen r nz v s nv x ny prior h⟩

end DeviceBinding.TripleProfile.Swap
