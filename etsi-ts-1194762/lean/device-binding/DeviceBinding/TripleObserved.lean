-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TriplePrivacy
import DeviceBinding.BbsDrawVisible

/-! # The entire public view of two distinct dates after actual issuance

Empty initial tagged tables and ordinary mask draws. Keep the two
issuer laws separate. Signing refusal, preparation failure, both
post-attempt caches and the result of rereading all three addresses
remain observable. The PS holder projection retains its public key.
-/

namespace DeviceBinding.TripleProfile
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal TripleReplay AnonymousEnrollment
open DateComparison.Six (Record VectorKey)
open BbsDatePm.Config (cache empty)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192

variable (p : Parameters) (M V : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

section Bbs
variable [DecidableEq GT]

noncomputable def bObserver := BbsDraw.observe <$> signBbs p M draw e

noncomputable def bModel (shown : BLSScalar) (ny : BlsG1)
    (aux : IssuerSample BlsG1) : ProbComp BReport := do
  let i ← draw
  let C := left p i
  let w := (fun z => (z.1,cache z.2)) <$> publicBbs p i shown ny aux empty
  Prod.mk i <$> recorded (BbsDatePm.setting (C.ports e) C.check) w

theorem bObserved (ready : (DatePm.Ordered.ps p).Ready M)
    (nz : Bm p.gen p.domain M ≠ 0) (aux : IssuerSample BlsG1) (valid : aux.Valid p.x) :
    bObserver p M draw e =ᵈ BbsDraw.model (bModel p draw e (M 0) (visibleNym p M) aux) := by
  unfold bObserver signBbs BbsDraw.issue BbsDraw.model
  refine EvalDistEq.trans ?_ ((BbsDraw.publicFlag p.x p.x_ne).bind_left
    (fun stop => if stop then pure none else
      some <$> bModel p draw e (M 0) (visibleNym p M) aux))
  rw [map_bind,bind_map_left]
  refine EvalDistEq.bind_right BbsDraw.exponents fun c => ?_
  by_cases bad : c = 0 ∨ p.x + c = 0
  · have refuse : checkedBbsSign p.gen p.domain p.x c M = none := by
      classical
      rcases bad with rfl|z
      · simp [checkedBbsSign]
      · simp [checkedBbsSign,z]
    simp only [refuse,BbsDraw.flag,decide_eq_true_eq,ite_eq_left bad,map_pure]
    exact EvalDistEq.rfl
  · obtain ⟨ne,den⟩ := not_or.mp bad
    obtain ⟨signed,sig⟩ := checkedBbsSign_success p.gen p.domain p.x c M p.x_ne ne den nz
    let a := (p.x + c)⁻¹ • Bm p.gen p.domain M
    have common : afterBbs p M draw e a c =ᵈ bModel p draw e (M 0) (visibleNym p M) aux := by
      unfold afterBbs bModel
      refine EvalDistEq.bind_right draw fun i => ?_
      obtain ⟨cr,seed⟩ := install p i M a c ready ne nz sig
      have ok : Ready p i M a c := ⟨ready,ready.admits,signed,cr,seed⟩
      have bound := privateBbs p i M a c ok aux valid empty ∅ (by
        rintro (t|⟨j,t⟩) _ _ ha
        · contradiction
        · fin_cases j <;> contradiction)
      rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at bound
      let C := left p i
      let U := BbsDatePm.setting (C.ports e) C.check
      have h := (Session.eq_of_zero bound).map (fun z => (z.1,cache z.2))
      exact (h.bind_left (fun z => do
        let r ← replay U z
        pure (z,r))).map (Prod.mk i)
    simp only [signed,BbsDraw.flag,decide_eq_true_eq,ite_eq_right bad,map_bind,map_pure]
    change (afterBbs p M draw e a c >>= pure ∘ some) =ᵈ _
    rw [← map_eq_bind_pure_comp]
    exact common.map some

end Bbs

section Ps
variable [DecidableEq (PSDatePm.Address GT 6 2 1)]

abbrev PSObservation (GT : Type) := VectorKey × Nonce ×
  Report (PSDatePm.Address GT 6 2 1) (PSDatePm.Packet 6 2 1 2 BLSScalar)

noncomputable def pObserver : ProbComp (PSObservation GT) :=
  (fun z : PReport GT => (z.1.key,z.2)) <$> signPs p M draw e base (fun _ => none)

theorem pCompared (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (r : (DatePm.Ordered.ps p).Ready M) (s : (DatePm.Ordered.ps p).Ready V)
    (shown : M 0 = V 0) (ny : visibleNym p M = visibleNym p V) :
    pObserver p M draw e base =ᵈ pObserver p V draw e base := by
  simp only [pObserver,signPs,map_bind,Functor.map_map]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ fun u => ?_
  refine EvalDistEq.bind_right _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := right p pk
  have law (m : Record) (ok : (DatePm.Ordered.ps p).Ready m) :
      realPs p i m e base k u (fun _ => none) =ᵈ
      publicPs p i e base pk (m 0) (visibleNym p m) (fun _ => none) := by
    have h := privatePs p i m e base k u gen ok (fun _ => none) ∅
      (fun _ _ _ a => nomatch a)
    rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at h
    exact Session.eq_of_zero h
  have left := law M r
  rw [shown,ny] at left
  have both := (left.trans (law V s).symm).map (fun z => (z.1.map Prod.fst,z.2))
  exact (both.bind_left (fun z => do
    let check ← replay (C.setting e) z
    pure (z,check))).map (fun z => (pk,i,z))

end Ps

variable [DecidableEq GT] [DecidableEq (PSDatePm.Address GT 6 2 1)]

theorem distinct_dates (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    ∃ M V : Record, M 0 = V 0 ∧ M 1 ≠ V 1 ∧ visibleNym p M = visibleNym p V ∧
      (DatePm.Ordered.ps p).Ready M ∧ (DatePm.Ordered.ps p).Ready V ∧
      Bm p.gen p.domain M ≠ 0 ∧ Bm p.gen p.domain V ≠ 0 ∧
      bObserver p M draw e =ᵈ bObserver p V draw e ∧
      pObserver p M draw e base =ᵈ pObserver p V draw e base := by
  obtain ⟨m,v,shown,diff,r,s,nz,nv,eq⟩ := DatePm.Ordered.twoFeasible p
  have ny : visibleNym p m = visibleNym p v :=
    (polynomial p (0,0) m).symm.trans (eq.trans (polynomial p (0,0) v))
  let aux : IssuerSample BlsG1 := ⟨⟨Bm p.gen p.domain m,nz⟩,p.x • Bm p.gen p.domain m⟩
  have left := bObserved p m draw e r nz aux rfl
  rw [shown,ny] at left
  exact ⟨m,v,shown,diff,ny,r,s,nz,nv,left.trans (bObserved p v draw e s nv aux rfl).symm,
    pCompared p m v draw e base gen r s shown ny⟩

end DeviceBinding.TripleProfile
