-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixPath

/-! Extract a successful signing branch for the exact M supplied by
Six.joint. Its small failure bound rules out an identically refusing
BBS issuer. No extra pseudonym predicate is assumed on M. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option Elab.async false

noncomputable def bbsNonce : ProbComp Nonce := nonce <$> ($ᵗ Challenge)

theorem small : (2 ^ 250 : ℝ≥0∞)⁻¹ < 1 := by
  rw [ENNReal.inv_lt_one]
  exact one_lt_pow₀ (by norm_num) (by decide)

theorem witness_of_bound {A : Type} (src : ProbComp A) (pass : A → Prop)
    (bound : Pr{let z ← src}[¬pass z] < 1) : ∃ z ∈ support src, pass z := by
  by_contra miss
  apply not_le_of_gt bound
  exact (prEvent_eq_one_of_forall_mem_support src _ (fun z hz yes => miss ⟨z,hz,yes⟩)).ge

variable (p : Parameters) (M : Record) (a : BlsG1) (c : BLSScalar)

def Signed : Prop :=
  checkedBbsSign p.gen p.domain p.x c M = some (a,c) ∧ SigEq p.gen p.domain p.x M a c

theorem nonzero (ok : Signed p M a c) :
    c ≠ 0 ∧ Bm p.gen p.domain M ≠ 0 := by
  have E := ok.1
  unfold checkedBbsSign at E
  dsimp only at E
  split at E
  · contradiction
  next h => exact ⟨fun z => h (.inr (.inl z)),fun z => h (.inr (.inr (.inr z)))⟩

theorem bbs_signed {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (bound : Pr{let z ← signBbs p M bbsNonce e}[¬ bbsOK p M z] ≤ (2 ^ 250 : ℝ≥0∞)⁻¹) :
    ∃ (a : BlsG1) (c : BLSScalar), Signed p M a c := by
  obtain ⟨z,_,ok⟩ := witness_of_bound (signBbs p M bbsNonce e) (bbsOK p M) (bound.trans_lt small)
  rcases z with _ | ⟨m,⟨u,t⟩,r⟩
  · exact False.elim ok
  · change m = M ∧ checkedBbsSign p.gen p.domain p.x t M = some (u,t) ∧
      SigEq p.gen p.domain p.x m u t ∧ r.2.2.1 = some true at ok
    obtain ⟨rfl,call,sig,_⟩ := ok
    exact ⟨u,t,call,sig⟩

theorem ready_bbs (n : Nonce) (one : M 1 = 1) (ok : Signed p M a c) :
    (input p n M 0).Eligible (DatePm.Ordered.witness p n M a c) p.x := by
  obtain ⟨ne,num⟩ := nonzero p M a c ok
  have rel := (DatePm.Ordered.inputs p M).related
    ((DatePm.Ordered.bbs p n).toConfig.request n.val) (DatePm.Ordered.indexPlan p n)
    p.x c a ok.2 rfl p.x_ne ne num rfl
  refine ⟨rel.toIssued,rfl,Nat.zero_le _,?_⟩
  change (M 1).val ≤ 40176
  rw [one]
  decide

end DeviceBinding.DateComparison.Six.Sharp
