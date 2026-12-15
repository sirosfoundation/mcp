-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.DatePrivacyTransfer

/-! # Public choice with the old proof as the only DATE privacy input

The two branches keep their own cache, request, acceptance and failure
behavior. In the PS branch the auxiliary BBS pair is a mathematical
comparison witness only. The PS presentation and simulator receive no
pair. The replacement charge is incurred only on that branch. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open ENNReal
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)]
    (draw : ProbComp Nonce)
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})


noncomputable def charge (m : ℕ) : Start GT → ℝ≥0∞
  | .bbs _ => (m : ℝ≥0∞) / blsOrder
  | .ps _ => (m : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹

variable (gen : Function.Surjective fun r : BLSScalar => r • base.val)
include gen

theorem psPublic (p : Parameters) (M : Record) (τ : PTable GT)
    (ready : (DatePm.Ordered.ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ :=
  fromBbs p M draw e base τ ⟨⟨base.val,base.property⟩,p.x • base.val⟩
    ready gen num rfl prior cover

theorem choice (p : Parameters) (M : Record) (aux : IssuerSample BlsG1)
    (start : Start GT) (m : ℕ) (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0)
    (cover : Covered p M aux start m) :
    Session.tv (present draw e base p M start)
      (simulate draw e base aux (label p (M 0) start)) ≤ charge m start := by
  cases start with
  | bbs σ =>
    obtain ⟨_,valid,old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inl).trans
      ((bPrivate p M draw e σ aux ready num valid old h).trans
        (ENNReal.div_le_div_right (by exact_mod_cast sz) _))
  | ps τ =>
    obtain ⟨old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inr).trans
      ((psPublic draw e base gen p M τ ready num old h).trans
        (add_le_add (ENNReal.div_le_div_right (by exact_mod_cast sz) _) le_rfl))

theorem publicChoice {Z : Type} (setup : ProbComp Z) (p : Z → Parameters)
    (M : Z → Record) (start : Z → Start GT) (aux : Z → IssuerSample BlsG1)
    (m : Z → ℕ) (ok : ∀ z ∈ support setup, (DatePm.Ordered.ps (p z)).Ready (M z) ∧
      Bm (p z).gen (p z).domain (M z) ≠ 0 ∧ Covered (p z) (M z) (aux z) (start z) (m z)) :
    let pub := fun z => label (p z) (M z 0) (start z)
    Session.tv (setup >>= fun z => Prod.mk (pub z) <$> present draw e base (p z) (M z) (start z))
      (setup >>= fun z => Prod.mk (pub z) <$> simulate draw e base (aux z) (pub z)) ≤
      Session.average setup (fun z => charge (m z) (start z)) := by
  intro pub
  refine public_cost setup pub _ _ _ fun z hz => ?_
  exact choice draw e base gen (p z) (M z) (aux z) (start z) (m z)
    (ok z hz).1 (ok z hz).2.1 (ok z hz).2.2

end DeviceBinding.DateComparison.Six.Transfer
