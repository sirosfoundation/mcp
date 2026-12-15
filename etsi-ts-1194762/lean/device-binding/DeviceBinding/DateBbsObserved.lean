-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateObserved
import DeviceBinding.DateSelectedSix
import DeviceBinding.DatePmSharedOverlap

/-! # The registered BBS signing draw followed by both verifier reads

A public frame carries the disclosed coordinate and zero placeholders.
Each use installs new commitments before the wallet simulator is called.
Old replies are retained even on a failed wallet attempt. The outer
option denotes a signing refusal, before the nonce is drawn.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

structure BSetup where
  config : Nonce → BbsDate.Config 6 2 BLSScalar
  frames : ∀ i, (config i).Single 5
  digest : ByteArray → BindingDigest

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (σ : BTable) (aux : IssuerSample BlsG1)

noncomputable def bPublic (disclosure : BLSScalar) : BSetup :=
  ⟨bb p,fun i => input p i (DatePm.Ordered.stripped disclosure) 0,p.digest⟩

noncomputable def bAfter (a : BlsG1) (c : BLSScalar) : ProbComp BReport := do
  let i ← draw
  let B := bb p i
  let out := (input p i M 0).rebuilt (DatePm.Ordered.witness p i M a c)
    (recipeBbs p.digest) σ
  Prod.mk i <$> recorded (BbsDate.setting (B.ports e) B.check) out

noncomputable def bAttempt :=
  BbsDraw.issue p.gen p.domain p.x M (bAfter p M draw e σ)

noncomputable def bView := BbsDraw.observe <$> bAttempt p M draw e σ

noncomputable def bAfterSim (pub : BSetup) : ProbComp BReport := do
  let i ← draw
  let B := pub.config i
  let out := (pub.frames i).rebuildSim (recipeBbs pub.digest) aux σ
  Prod.mk i <$> recorded (BbsDate.setting (B.ports e) B.check) out

noncomputable def bSim (pub : BSetup) := BbsDraw.model (bAfterSim draw e σ aux pub)

omit [DecidableEq GT] in
theorem bStrip (i : Nonce) :
    (input p i M 0).rebuildSim (recipeBbs p.digest) aux σ =
      ((bPublic p (M 0)).frames i).rebuildSim (recipeBbs p.digest) aux σ := by
  let X := input p i M 0
  let Y := input p i (DatePm.Ordered.stripped (M 0)) 0
  have installed (v : Points) :
      (X.route (recipeBbs p.digest) v).install v =
        (Y.route (recipeBbs p.digest) v).install v := by
    have eq := DatePm.Ordered.sameVisible p M
    unfold X Y input BbsDate.Config.Single.route BbsDate.Config.Single.install
      DatePm.Ordered.single HolderInputs.statement
    simp only [eq]
    congr 2
  change X.rebuildSim _ _ _ = Y.rebuildSim _ _ _
  unfold BbsDate.Config.Single.rebuildSim
  congr 1
  funext v
  unfold BbsDate.Config.Single.launchSim
  rw [installed]

def BCover (prior : Finset BbsDate.Addresses) : Prop :=
  ∀ i j v, (input p i M 0).named (recipeBbs p.digest) j v → (σ j).isSome → j ∈ prior

theorem bPrivate (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (valid : aux.Valid p.x)
    (prior : Finset BbsDate.Addresses) (cover : BCover p M σ prior) :
    Session.tv (bView p M draw e σ) (bSim draw e σ aux (bPublic p (M 0))) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  refine issue_cost p.gen p.domain p.x M (bAfter p M draw e σ) p.x_ne num
    (bAfterSim draw e σ aux (bPublic p (M 0))) _ ?_
  intro a c ne sig
  unfold bAfter bAfterSim
  refine mix_cost _ _ _ _ fun i => ?_
  let S := input p i M 0
  let W := DatePm.Ordered.witness p i M a c
  have ok := DatePm.Ordered.eligible p i M 0 a c ready ne num sig
  have bound := S.rebuilt_privacy W p.x ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩ aux valid
    (recipeBbs p.digest) σ prior (cover i)
  unfold S at bound
  rw [bStrip p M σ aux i] at bound
  exact (keep_cost _ _ _).trans ((replay_cost _ _ _).trans bound)

theorem bFresh (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) (valid : aux.Valid p.x) :
    BbsDraw.observe <$> signBbs p M draw e =ᵈ
      bSim draw e (fun _ => none) aux (bPublic p (M 0)) := by
  have eq := bPrivate p M draw e (fun _ => none) aux ready num valid ∅
    (fun _ _ _ _ h => nomatch h)
  rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at eq
  exact Session.eq_of_zero eq

end DeviceBinding.DateComparison.Six
