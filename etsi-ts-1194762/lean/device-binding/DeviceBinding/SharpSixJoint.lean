-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixPsPath

/-! Three issuer-specific installations at one admitted record.
The common challenge indexes supported paths in separate sampled
experiments. There is no shared physical hash, no conditioning on
success and no identification of the three packet distributions. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
set_option Elab.async false

variable (p : Parameters) {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

include p in
theorem generates : Function.Surjective (fun a : BLSScalar => a • base.val) := by
  intro v
  obtain ⟨s,hs⟩ := p.cyclic.surjective base.val
  obtain ⟨r,hr⟩ := p.cyclic.surjective v
  change s • p.ped.Y1 = base.val at hs
  have nz : s ≠ 0 := fun h => base.property (by rw [← hs,h,zero_smul])
  refine ⟨r / s,?_⟩
  change (r / s) • base.val = v
  rw [← hs,← mul_smul,div_mul_cancel₀ _ nz]
  exact hr

variable [DecidableEq GT]

theorem bbs_refusal (M : Record) (a : BlsG1) (c : BLSScalar) (signed : Signed p M a c) :
    Pr{let z ← signBbs p M bbsNonce e}[z = none] = 2 / (blsOrder : ℝ≥0∞) := by
  classical
  rw [← BbsDraw.refused p.gen p.domain p.x M p.x_ne (nonzero p M a c signed).2]
  unfold signBbs BbsDraw.issue
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite]
  refine tsum_congr fun t => ?_
  cases checkedBbsSign p.gen p.domain p.x t M with
  | none => simp
  | some v =>
    rcases v with ⟨u,s⟩
    rw [ite_eq_right (by simp)]
    have fail : Pr{let z ← (do
        let z ← afterBbs p M bbsNonce e u s
        pure (some (M,(u,s),z)))}[z = none] = 0 := by
      apply prEvent_eq_zero_of_forall_mem_support
      intro z hz
      simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
      obtain ⟨_,_,rfl⟩ := hz
      exact Option.some_ne_none _
    rw [fail,mul_zero]

variable [DecidableEq (PSDate.Address GT 6 2 1)] [DecidableEq (SharpVec.Address 6 2 1)]

local notation "C" => config p
local notation "X" => ByIssuer.pair C contextPs e
local notation "J" => PSDate.Config.signer C e base

def Rates (M : Record) : Prop :=
  Pr{let z ← signBbs p M bbsNonce e}[¬ bbsOK p M z] ≤ (2 ^ 250 : ℝ≥0∞)⁻¹ ∧
  Pr{let z ← signBbs p M bbsNonce e}[z = none] = 2 / (blsOrder : ℝ≥0∞) ∧
  (∀ t : (C).Tape, Pr{let z ← (X).onlineOriginal J (live p e M t)}[
    (X).Accepted (PSDate.Config.binds (fun i => (packed i).val)) z ∧
    z.2.1 = [M] ∧ z.2.2.2.1.1.digest =
      digestAt p.digest (contextPs (PS.publicKey p.bp₂ z.1))
        (packed z.2.2.1) z.2.2.2.1.1.commitments] = 1) ∧
  Pr{let z ← run p M sampledNonce}[passed p M z] = (1 - fee) ^ 4 ∧
  Pr{let z ← run p M sampledNonce}[
    z.2.nonce = none ∧ z.2.log = [] ∧ z.2.result = (none,empty)] = fee

theorem three :
    ∃ (M : Record) (a : BlsG1) (c : BLSScalar),
      M 1 = 1 ∧ M 2 ≠ M 1 ∧
      (∀ n, (bb p n).admits M) ∧ (∀ pk, (pp p pk).admits M) ∧
      (∀ k, SharpVec.Honest.Admissible (install p k) policy M (publicHolder p M) (holder p M)) ∧
      Signed p M a c ∧ Rates p e base M ∧
      ∀ i : Challenge,
        (input p (nonce i) M 0).ds.nonce = packed i ∧
        BbsPath p M a c i e ∧
        (∀ t : (C).Tape, PsPath p M i e base t) ∧
        (∀ k, ∃ z ∈ support (run p M sampledNonce),
          z.1 = k ∧ passed p M z ∧ WalletPath p M i z) := by
  obtain ⟨M,one,diff,adB,adP,bbs,ps,_⟩ :=
    DeviceBinding.DateComparison.Six.joint p e base (generates p base)
  obtain ⟨a,c,signed⟩ := bbs_signed p M e bbs
  refine ⟨M,a,c,one,diff,adB,fun _ => adP,admissible p M one adP,signed,?_,fun i => ?_⟩
  · exact ⟨bbs,bbs_refusal p e M a c signed,fun t => (ps t).1,price p M sampledNonce one adP⟩
  · exact ⟨same_nonce p i M,bbs_path p M a c i e one signed,
      fun t => ps_path p M i e base t (ps t).1,path p M i one adP⟩

end DeviceBinding.DateComparison.Six.Sharp
