-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateChoice

/-! # Acceptance on the released view with the digest recomputed

The observer's test checks the actual verifier decision, the fresh
nonce and the digest from the published context and packet. A signer
refusal or wallet abort fails the test. The complete attempted cache
remains in the measured view. This test is intentionally stronger than
accepting the local equations on a supplied digest.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

open AnonymousEnrollment
variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

def bPass (pub : BSetup) (z : Option BReport) : Prop :=
  ∃ (i : Nonce) (r : Report BbsDate.Addresses (BbsDate.Packet 6 2 BLSScalar))
      (o : BbsDate.Decorated (BbsDate.Packet 6 2 BLSScalar)),
    z = some (i,r) ∧ r.1.1 = some o ∧ r.2.1 = some true ∧ r.2.2 = r.1.2 ∧
    MatchesBbs (pub.frames i) (recipeBbs pub.digest) o.1

def pPass (pub : PSetup) (shown : BLSScalar) (z : PVisible GT) : Prop :=
  let r := z.2.2
  ∃ o, r.1.1 = some o ∧ r.2.1 = some true ∧ r.2.2 = r.1.2 ∧
    o.1.issuer = z.1 ∧ o.1.nonce = pluginNonce z.2.1 ∧
    o.1.disclosed = (fun _ => shown) ∧
    o.1.digest = digestAt pub.digest (contextPs z.1) o.1.nonce o.1.commitments

section Bbs
variable [DecidableEq GT] (σ : BTable)

theorem bReleased (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0)
    (prior : Finset BbsDate.Addresses)
    (cover : ∀ i, CoreCover (input p i M 0) σ prior) :
    Pr{let z ← bView p M draw e σ}[¬ bPass (bPublic p (M 0)) z] ≤
      (prior.card : ℝ≥0∞) / blsOrder + (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  let good := fun z : BReport => bPass (bPublic p (M 0)) (some z)
  have cond (a : BlsG1) (c : BLSScalar) (ne : c ≠ 0)
      (sig : SigEq p.gen p.domain p.x M a c) :
      Pr{let z ← bAfter p M draw e σ a c}[¬ good z] ≤
        (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance 5 2 := by
    unfold bAfter
    apply prEvent_bind_le_of_forall_le
    intro i
    let B := bb p i
    let S := input p i M 0
    let w := DatePm.Ordered.witness p i M a c
    let V := BbsDate.setting (B.ports e) B.check
    let W := S.rebuilt w (recipeBbs p.digest) σ
    have ok := DatePm.Ordered.eligible p i M 0 a c ready ne num sig
    have adm : S.Eligible w p.x := ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩
    have law := recorded_law V σ W
      (fun z hz => bbs_rebuilt_stable S w _ σ e (layout p i M 0) adm hz)
    rw [prEvent_map]
    erw [law,prEvent_map]
    refine (prEvent_mono_of_support W _ _ ?_).trans
      (abort_rebuilt S w _ σ adm prior (cover i))
    intro z hz h
    cases ho : z.1 with
    | none => rfl
    | some o =>
      exfalso
      apply h
      refine ⟨i,_,o,rfl,ho,?_,rfl,?_⟩
      · simp only [ho,Option.map_some]
      · exact rebuilt_fields S w (recipeBbs p.digest) σ hz ho
  have bound := BbsDraw.single p.gen p.domain p.x M (bAfter p M draw e σ)
    good p.x_ne num _ cond
  rw [bView,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans (bound.trans ?_)
  · intro z hz h
    cases z with
    | none => exact False.elim h
    | some t => exact hz h.2.2.2
  · rw [add_left_comm]
    exact add_le_add le_rfl ((add_le_add le_rfl le_self_add).trans (DatePm.six 2 (by decide)))

end Bbs

section Ps
variable [DecidableEq (PSDate.Address GT 6 2 1)] (τ : PTable GT)

theorem pReleased (ready : (DatePm.Ordered.ps p).Ready M) :
    Pr{let z ← pView p M draw e base τ}[pPass (pPublic p) (M 0) z] = 1 := by
  rw [pView,prEvent_map]
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [signPs,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨sk,_,u,_,n,_,result,hr,rfl⟩ := hz
  let C := pp p (PS.publicKey p.bp₂ sk)
  let w := C.issuedHolder base M sk u
  let W := C.rebuilt e p.cyclic w (pluginNonce n) (recipePs p.digest) τ
  have ok := C.issuedValid e base M ready.lo ready.hi sk u
  have stable : ∀ z ∈ support (packetOf <$> W), Stable (C.setting e) τ z := by
    intro z h
    rw [support_map] at h
    obtain ⟨r,ht,rfl⟩ := h
    exact (ps_rebuilt_stable C e p.cyclic w (pluginNonce n) (recipePs p.digest) τ ok ht).1
  erw [recorded_law (C.setting e) τ _ stable,support_map] at hr
  obtain ⟨r,hr,rfl⟩ := hr
  rw [support_map] at hr
  obtain ⟨z,hz,rfl⟩ := hr
  obtain ⟨_,o,ho,key,nonce,shown,dg,_⟩ :=
    ps_rebuilt_stable C e p.cyclic w (pluginNonce n) (recipePs p.digest) τ ok hz
  refine ⟨o.1,?_,?_,rfl,key,nonce,shown,?_⟩
  · simp only [packetOf,ho,Option.map_some]
  · simp only [packetOf,ho,Option.map_some]
  · exact dg

end Ps

end DeviceBinding.DateComparison.Six
