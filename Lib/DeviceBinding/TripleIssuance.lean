-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TripleProfile
import DeviceBinding.DatePmLiveOverlap

/-! # One signing attempt and three actual verifier reads

Sign the same admissible input before sampling the nonce, then rebuild
the issuer-dependent context and public digest. BBS can refuse to sign.
Both use ordinary random PM masks. A bad PM mask leaves the BBS prefix
in its cache, whereas PS aborts before the first read. No resampling. -/

namespace DeviceBinding.TripleProfile

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal TripleReplay
open DateComparison.Six (Record)
open BbsDatePm.Config (empty)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

abbrev Report (H Out : Type) :=
  Result H Out × Option Bool × Cache H FieldWord

abbrev BReport := Nonce × Report BbsDatePm.Addresses (BbsDatePm.Packet 6 2 2 BLSScalar)
def visibleNym := (M 2 + M 1 * p.z) • p.op

section Bbs

variable [DecidableEq GT]

noncomputable def afterBbs (a : BlsG1) (c : BLSScalar) : ProbComp BReport := do
  let n ← draw
  let C := left p n
  let wallet := bbs C (template p n M) (DatePm.Ordered.witness p n M a c)
    (recipe p (M 0) (visibleNym p M)) (by decide) false empty
  Prod.mk n <$> recorded (BbsDatePm.setting (C.ports e) C.check) wallet

noncomputable def signBbs :=
  BbsDraw.issue p.gen p.domain p.x M (afterBbs p M draw e)

def bbsOK :=
  BbsDraw.succeeds p.gen p.domain p.x M (fun z : BReport => z.2.2.1 = some true)

theorem bbs_first (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← signBbs p M draw e}[¬ bbsOK p M z] ≤
      2 / (blsOrder : ℝ≥0∞) + (BbsDate.Config.Single.allowance 5 2 + (blsOrder : ℝ≥0∞)⁻¹) := by
  refine BbsDraw.single p.gen p.domain p.x M (afterBbs p M draw e)
    (fun z : BReport => z.2.2.1 = some true) p.x_ne num _ ?_
  intro a c ne sig
  unfold afterBbs
  apply prEvent_bind_le_of_forall_le
  intro n
  rw [prEvent_map]
  obtain ⟨ok,seed⟩ := install p n M a c ready ne num sig
  have E := bbs_bound e (left p n) (template p n M) (DatePm.Ordered.witness p n M a c)
    (recipe p (M 0) (visibleNym p M)) (by decide) false (layout p n M) p.x ok seed empty
    ∅ (fun _ _ h => nomatch h)
  simp only [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at E
  exact E.trans (add_le_add le_rfl ((left p n).abort_le _ _ seed))

end Bbs

abbrev PReport (GT : Type) := PSDate.Holder 6 BLSScalar × Nonce ×
  Report (PSDatePm.Address GT 6 2 1) (PSDatePm.Packet 6 2 1 2 BLSScalar)

abbrev PTable (GT : Type) := PSDatePm.Config.Table GT 6 2 1

section Ps
variable [DecidableEq (PSDatePm.Address GT 6 2 1)] (τ : PTable GT)

noncomputable def signPs : ProbComp (PReport GT) := do
  let sk ← $ᵗ PS.Secret BLSScalar 6
  let C := right p (PS.publicKey p.bp₂ sk)
  let u ← (C.toConfig.signer e base).draw sk
  let w := C.toConfig.issuedHolder base M sk u
  let n ← draw
  let q := (template p n M).ds.nonce
  let wallet := ps e C w q (digest p (M 0) (visibleNym p M) C.context q) p.cyclic τ
  (fun z => (w,n,z)) <$> recorded (C.setting e) wallet

def psOK (z : PReport GT) : Prop :=
  z.1.record = M ∧ PS.verify e p.bp₂ z.1.key M z.1.signature ∧ z.2.2.2.1 = some true

theorem ps_first (ready : (DatePm.Ordered.ps p).Ready M) :
    Pr{let z ← signPs p M draw e base τ}[¬ psOK p M e z] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  unfold signPs
  apply prEvent_bind_le_of_forall_le
  intro sk
  apply prEvent_bind_le_of_forall_le
  intro u
  apply prEvent_bind_le_of_forall_le
  intro n
  let C := right p (PS.publicKey p.bp₂ sk)
  let w := C.toConfig.issuedHolder base M sk u
  let q := (template p n M).ds.nonce
  let d := digest p (M 0) (visibleNym p M) C.context q
  have ok := (fresh p M e base sk u ready).2.2.1
  have E := ps_exact e C w q d p.cyclic τ ok
  dsimp only
  rw [prEvent_map]
  rw [← E]
  apply prEvent_mono
  intro z h eq
  exact h ⟨rfl,ok.pair.issued,eq⟩

end Ps

variable [DecidableEq GT] [DecidableEq (PSDatePm.Address GT 6 2 1)] (τ : PTable GT)

theorem one_attempt :
    ∃ M : Record, M 1 = 1 ∧ M 2 ≠ M 1 ∧ (∀ n, (left p n).admits M) ∧
      (∀ pk, (right p pk).admits M ∧ (right p pk).polynomial M = visibleNym p M) ∧
      Pr{let z ← signBbs p M draw e}[¬ bbsOK p M z] ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← signPs p M draw e base τ}[¬ psOK p M e z] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let n : Nonce := ⟨bytes (List.replicate 32 0),by decide⟩
  obtain ⟨m,_,_,diff,one,ready,adm,_,_,num,_⟩ := DatePm.Ordered.feasible p n
  exact ⟨m,one,diff,fun _ => adm,fun pk => ⟨ready.admits,polynomial p pk m⟩,
    (bbs_first p m draw e ready num).trans (DatePm.six 2 (by decide)),
    ps_first p m draw e base τ ready⟩

end DeviceBinding.TripleProfile
