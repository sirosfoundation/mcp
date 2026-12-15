-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateApplications
import DeviceBinding.BbsDrawOne

/-! # Both honest two-slot clients from a raw record

In each case sign before drawing the verifier nonce, recompute the
public context with the actual issuer key, reblind the commitments,
and reverify the returned packet in the post-attempt cache. A BBS
refusal halts before presentation. A subsequent abort retains the
attempt cache. PS signs with a fresh nonzero multiple. This is an
honest execution law, not a transfer between forgery advantages. -/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

abbrev Report (H Out : Type) :=
  Result H Out × Option Bool × Cache H FieldWord

abbrev BReport := Nonce × Report BbsDate.Addresses (BbsDate.Packet 6 2 BLSScalar)

section Bbs

variable [DecidableEq GT]

noncomputable def afterBbs (a : BlsG1) (c : BLSScalar) : ProbComp BReport := do
  let n ← draw
  let C := bb p n
  let wallet := (input p n M 0).rebuilt (DatePm.Ordered.witness p n M a c)
    (recipeBbs p.digest) (fun _ => none)
  Prod.mk n <$> recorded (BbsDate.setting (C.ports e) C.check) wallet

noncomputable def signBbs :=
  BbsDraw.issue p.gen p.domain p.x M (afterBbs p M draw e)

def bbsOK :=
  BbsDraw.succeeds p.gen p.domain p.x M (fun z : BReport => z.2.2.1 = some true)

/-- The only excluded signing exponents are zero and the one cancelling
the issuer scalar. The subsequent attempt is charged just once. -/
theorem bbs_first (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← signBbs p M draw e}[¬ bbsOK p M z] ≤
      2 / (blsOrder : ℝ≥0∞) + BbsDate.Config.Single.allowance 5 2 := by
  refine BbsDraw.single p.gen p.domain p.x M (afterBbs p M draw e)
    (fun z : BReport => z.2.2.1 = some true) p.x_ne num _ ?_
  intro a c ne sig
  unfold afterBbs
  apply prEvent_bind_le_of_forall_le
  intro n
  rw [prEvent_map]
  have ok := DatePm.Ordered.eligible p n M 0 a c ready ne num sig
  have E := bbs_rebuilt_decision (input p n M 0) (DatePm.Ordered.witness p n M a c)
    (recipeBbs p.digest) (fun _ => none) e (layout p n M 0) (x := p.x)
    ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩ ∅ (fun _ _ h => nomatch h)
  simp only [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at E
  exact E

end Bbs

abbrev PReport (GT : Type) := PSDate.Holder 6 BLSScalar × Nonce ×
  Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)

section Ps

variable [DecidableEq (PSDate.Address GT 6 2 1)] (τ : PTable GT)

noncomputable def signPs : ProbComp (PReport GT) := do
  let sk ← $ᵗ PS.Secret BLSScalar 6
  let C := pp p (PS.publicKey p.bp₂ sk)
  let u ← (C.signer e base).draw sk
  let w := C.issuedHolder base M sk u
  let n ← draw
  let wallet := C.rebuilt e p.cyclic w (input p n M 0).ds.nonce (recipePs p.digest) τ
  let checked ← recorded (C.setting e) (packetOf <$> wallet)
  pure (w,n,checked)

def psOK (z : PReport GT) : Prop :=
  z.1.record = M ∧ PS.verify e p.bp₂ z.1.key M z.1.signature ∧ z.2.2.2.1 = some true

theorem ps_first (ready : (DatePm.Ordered.ps p).Ready M) :
    Pr{let z ← signPs p M draw e base τ}[psOK p M e z] = 1 := by
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [signPs,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨sk,_,u,_,n,_,result,hr,rfl⟩ := hz
  let C := pp p (PS.publicKey p.bp₂ sk)
  have ok := C.issuedValid e base M ready.lo ready.hi sk u
  have decision := ps_rebuilt_decision C e p.cyclic (C.issuedHolder base M sk u)
    (input p n M 0).ds.nonce (recipePs p.digest) τ ok
  exact ⟨rfl,ok.issued,not_not.mp ((prEvent_eq_zero_iff _ _).mp decision result hr)⟩

end Ps

variable [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)] (τ : PTable GT)

theorem one_attempt :
    ∃ M : Record, M 1 = 1 ∧ M 2 ≠ M 1 ∧ (∀ n, (bb p n).admits M) ∧
      (∀ pk, (pp p pk).admits M) ∧
      Pr{let z ← signBbs p M draw e}[¬ bbsOK p M z] ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
      Pr{let z ← signPs p M draw e base τ}[psOK p M e z] = 1 := by
  let n : Nonce := ⟨bytes (List.replicate 32 0),by decide⟩
  obtain ⟨m,_,_,diff,one,ready,adm,_,_,num,_⟩ := DatePm.Ordered.feasible p n
  refine ⟨m,one,diff,fun _ => adm,fun _ => ready.admits,?_,ps_first p m draw e base τ ready⟩
  exact (bbs_first p m draw e ready num).trans
    ((add_le_add le_rfl le_self_add).trans (DatePm.six 2 (by decide)))

end DeviceBinding.DateComparison.Six
