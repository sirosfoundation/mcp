-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowGrowth

/-! The independent holder uses exactly one checked signing draw. The simulator obtains its auxiliary input from the entitled prefix. It simulates the enrollment refusal without the signing exponent. -/

namespace DeviceBinding.BbsShows
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters) (M : Record)
  {S : Type} (a : Steps S) (notify : S → Bool → S) (s : S) (t : Table)
open AnonymousEnrollment

abbrev Entry := Record × BlsG1 × BLSScalar
noncomputable def issue (d : BLSScalar) : Option Entry :=
  Prod.mk M <$> checkedBbsSign p.gen p.domain p.x d M

noncomputable def held (r : Entry) :=
  Exposure.serve (attempt e p r.1 r.2.1 r.2.2)

noncomputable def enroll :=
  Exposure.service BbsDraw.exponents (issue p M) (held e p) a notify s t

noncomputable def resumption (front : Nonce → Published) (aux : Sample) :=
  Exposure.publicRun (Exposure.serve (fun i u => simulate e (front i) aux u))
    a notify s t (BbsDraw.flag 1 <$> BbsDraw.exponents)

variable (ready : (DatePm.Ordered.ps p).Ready M) (nz : Bm p.gen p.domain M ≠ 0)

include nz in
theorem publicRefusal :
    ((fun d => (issue p M d).isNone) <$> BbsDraw.exponents) =ᵈ
      BbsDraw.flag 1 <$> BbsDraw.exponents := by
  have E : (fun d => (issue p M d).isNone) = BbsDraw.flag p.x := by
    funext d
    classical
    by_cases bad : d = 0 ∨ p.x + d = 0
    · simp [issue,checkedBbsSign,BbsDraw.flag,p.x_ne,nz,bad]
    · simp [issue,checkedBbsSign,BbsDraw.flag,p.x_ne,nz,bad]
  rw [E]
  exact BbsDraw.publicFlag p.x p.x_ne

include ready nz in
theorem fromIssue (d : BLSScalar) (r : Entry) (hr : issue p M d = some r) :
    r.1 = M ∧ r.2.2 = d ∧ ∀ i, Ready p i M r.2.1 r.2.2 := by
  classical
  by_cases bad : d = 0 ∨ p.x + d = 0
  · simp [issue,checkedBbsSign,p.x_ne,nz,bad] at hr
  obtain ⟨ne,den⟩ := not_or.mp bad
  obtain ⟨signed,sig⟩ := checkedBbsSign_success p.gen p.domain p.x d M p.x_ne ne den nz
  rw [issue,signed] at hr
  cases hr
  refine ⟨rfl,rfl,fun i => ?_⟩
  obtain ⟨cr,seed⟩ := install p i M _ d ready ne nz sig
  exact ⟨ready,ready.admits,signed,cr,seed⟩

include ready nz
theorem growthOn (d : BLSScalar) (r : Entry) (hr : issue p M d = some r) :
    Exposure.Growth (held e p r) 3 := by
  obtain ⟨h,_,ok⟩ := fromIssue p M ready nz d r hr
  unfold held
  rw [h]
  exact growth _ _ _ _ _ ok

theorem size (n : ℕ) (small : CacheSize t n) {z}
    (hz : z ∈ support (enroll e p M a notify s t)) :
    z.2 = z.1.2.2 ∧ CacheSize z.2.2 (n + Exposure.reads a + 3*a.length) ∧
    ∃ d ∈ support BbsDraw.exponents, z.1.1 = (issue p M d).toList ∧
      (issue p M d = none → z.1.2 = ([], notify s true,t)) :=
  Exposure.serviceSize _ _ (held e p) a notify s t 3 n small
    (growthOn e p M ready nz) hz

noncomputable def cost (a : Steps S) (n : ℕ) :=
  Exposure.charge (fun j => (j : ℝ≥0∞) / blsOrder) 3 a n

theorem comparison (aux : Sample) (valid : aux.Valid p.x) (n : ℕ)
    (small : CacheSize t n) :
    Session.tv (Prod.snd <$> enroll e p M a notify s t)
      (resumption e a notify s t (fun i => published p i (M 0) (visibleNym p M)) aux)
    ≤ cost a n := by
  refine Exposure.continuation _ _ (held e p) _ a notify s t _
    (publicRefusal p M nz) _ 3 _ small (growthOn e p M ready nz) ?_
  intro d r hr
  obtain ⟨h,_,ok⟩ := fromIssue p M ready nz d r hr
  unfold held
  rw [h]
  exact Exposure.liftCall _ _ _ (fun i u j sz => single e p M _ _ i u aux (ok i) valid j sz)

end DeviceBinding.BbsShows
