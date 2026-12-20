-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TaggedDatePrior
import DeviceBinding.HonestPairLive

/-! # The same public observation through issuance and verifier replay

On each branch compose the two local simulations at the new digest.
The issuer choice and initial cache can be correlated with the public
installation. Eligibility is exactly the two-role admission and interval
condition. No condition on successful signing or presentation is added
to the observed experiment. -/

namespace DeviceBinding.DateComparison.Six.LocalCompletion
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

section Bbs
variable [DecidableEq GT] (σ : BTable) (aux : IssuerSample BlsG1)

theorem bbsPrivacy (ready : DateReady p M)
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
  have rel := (DatePm.Ordered.inputs p M).related
    ((DatePm.Ordered.bbs p i).toConfig.request i.val) (DatePm.Ordered.indexPlan p i)
    p.x c a sig rfl p.x_ne ne num rfl
  have ok : S.Eligible W p.x := ⟨rel.toIssued,rfl,ready.lo,ready.hi⟩
  have bound := S.tagged_privacy W p.x aux σ ok valid (recipeBbs p.digest) prior (cover i)
  unfold S at bound
  rw [bStrip p M σ aux i] at bound
  exact (keep_cost _ _ _).trans ((replay_cost _ _ _).trans bound)
end Bbs

section Ps
variable [DecidableEq (PSDate.Address GT 6 2 1)] (τ : PTable GT)

theorem psPrivacy (ready : DateReady p M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  let sim := pContinuation draw e base τ (pPublic p) (M 0)
  let : MeasurableSpace (PVisible GT) := ⊤
  have move (k : PS.Secret BLSScalar 6) :
      ((pp p (PS.publicKey p.bp₂ k)).signer e base).draw k >>= (fun _ =>
        sim (PS.publicKey p.bp₂ k)) =ᵈ sim (PS.publicKey p.bp₂ k) :=
    EvalDistEq.bind_const _ _
  have law := EvalDistEq.bind_right ($ᵗ PS.Secret BLSScalar 6) move
  unfold pSim PSDate.Config.publicKeys
  rw [bind_map_left,Session.tv]
  refine le_trans (le_of_eq (measureETVDist_congr EvalDistEq.rfl law.symm)) ?_
  simp only [pView,signPs,map_bind,map_pure]
  refine mix_cost _ _ _ _ fun k => mix_cost _ _ _ _ fun u => ?_
  unfold sim pContinuation
  refine mix_cost _ _ _ _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := pp p pk
  let w := C.issuedHolder base M k u
  have ok := C.issuedValid e base M ready.lo ready.hi k u
  have h := C.tagged_privacy e p.cyclic w (pluginNonce i) base.val τ ok gen
    (recipePs p.digest) prior (cover pk i)
  let save := fun (z : Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)) =>
    (pk,i,z)
  change Session.tv (recorded (C.setting e) (packetOf <$>
      C.rebuilt e p.cyclic w (pluginNonce i) (recipePs p.digest) τ) >>= pure ∘ save)
    (save <$> recorded (C.setting e) (packetOf <$> C.rebuildSim e p.cyclic
      (pluginNonce i) (recipePs p.digest) base.val τ pk (w.record ∘ C.rev))) ≤ _
  rw [← map_eq_bind_pure_comp]
  exact (keep_cost _ _ save).trans
    ((replay_cost (C.setting e) _ _).trans ((keep_cost _ _ packetOf).trans h))
end Ps

variable [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)]

theorem privacy (ready : DateReady p M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (aux : IssuerSample BlsG1) (start : Start GT) (m : ℕ)
    (cover : Covered p M aux start m) :
    Session.tv (present draw e base p M start)
      (simulate draw e base aux (label p (M 0) start)) ≤
      (m : ℝ≥0∞) / blsOrder := by
  cases start with
  | bbs σ =>
    obtain ⟨num,valid,old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inl).trans
      ((bbsPrivacy p M draw e σ aux ready num valid old h).trans
        (ENNReal.div_le_div_right (by exact_mod_cast sz) _))
  | ps τ =>
    obtain ⟨old,h,sz⟩ := cover
    exact (keep_cost _ _ Sum.inr).trans
      ((psPrivacy p M draw e base τ ready gen old h).trans
        (ENNReal.div_le_div_right (by exact_mod_cast sz) _))

/-- The same real distribution with one public observer. The privacy
cover counts potential addresses in both slots. It suffices for the
honest test too, which otherwise needs only the BBS core cover. -/
theorem presentation (ready : DateReady p M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (aux : IssuerSample BlsG1) (start : Start GT) (m : ℕ)
    (cover : Covered p M aux start m) :
    Pr{let z ← present draw e base p M start}[¬ pass (label p (M 0) start) z] ≤
        failure m start ∧
    Session.tv (present draw e base p M start)
      (simulate draw e base aux (label p (M 0) start)) ≤ (m : ℝ≥0∞) / blsOrder := by
  refine ⟨choice p M draw e base ready m start ?_,
    privacy p M draw e base ready gen aux start m cover⟩
  cases start with
  | ps => trivial
  | bbs σ =>
    obtain ⟨num,_,prior,h,sz⟩ := cover
    refine ⟨num,prior,sz,?_⟩
    intro i v a hit
    let q := ((input p i M 0).route (recipeBbs p.digest) v).install v
    exact h i (q.scalarKey a) v (q.scalarNames a) hit

end DeviceBinding.DateComparison.Six.LocalCompletion
