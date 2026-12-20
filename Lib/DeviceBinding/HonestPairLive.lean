-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.HonestPairWallet
import DeviceBinding.DateDeployment

/-! # Local checks through actual signing and public DATE release

Use the existing public choice and verifier. Retain the signing refusal,
the nonce, every wallet outcome and both caches. The BBS count only
covers prior core cells. PS permits an arbitrary prior table.
-/

namespace DeviceBinding.DateComparison.Six.LocalCompletion

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def Kept {H Out : Type} (σ : Cache H FieldWord) (r : Report H Out) : Prop :=
  (∀ j a, σ j = some a → r.2.2 j = some a) ∧ HonestPair.Footprint σ r.1

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

/-- The two-entry fixture needs the common admission policy and DATE
bounds alone. There is no condition on a pseudonym. -/
structure DateReady : Prop where
  admits : (config p).admits M
  lo : (config p).date.lo ≤ (M 1).val
  hi : (M 1).val ≤ (config p).date.hi

theorem fromOrdered (ready : (DatePm.Ordered.ps p).Ready M) : DateReady p M :=
  ⟨ready.admits,ready.lo,ready.hi⟩

theorem registration (ready : DateReady p M) (i : Nonce) (k : VectorKey) :
    SameConfig (bb p i) (pp p k) ∧ (bb p i).admits M ∧ (pp p k).admits M ∧
      (bb p i).indexes (bb p i).date.position = 1 ∧ (pp p k).pos (pp p k).date.position = 1 ∧
      (bb p i).context ≠ (pp p k).context := by
  obtain ⟨same,_,_,_,diff,l,r⟩ := Six.registration p i k
  exact ⟨same,ready.admits,ready.admits,l,r,diff⟩

section Bbs
variable [DecidableEq GT] (σ : BTable)

theorem bbsPublic (ready : DateReady p M)
    (num : Bm p.gen p.domain M ≠ 0)
    (prior : Finset BbsDate.Addresses)
    (cover : ∀ i, CoreCover (input p i M 0) σ prior) :
    Pr{let z ← bView p M draw e σ}[
      ¬ (bPass (bPublic p (M 0)) z ∧ ∃ r, z = some r ∧ Kept σ r.2)] ≤
      2 / (blsOrder : ℝ≥0∞) + ((prior.card : ℝ≥0∞) / blsOrder +
        BbsDate.Config.Single.allowance 5 2) := by
  let good := fun z : BReport => bPass (bPublic p (M 0)) (some z) ∧ Kept σ z.2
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
    have rel := (DatePm.Ordered.inputs p M).related
      ((DatePm.Ordered.bbs p i).toConfig.request i.val) (DatePm.Ordered.indexPlan p i)
      p.x c a sig rfl p.x_ne ne num rfl
    have adm : S.Eligible w p.x := ⟨rel.toIssued,rfl,ready.lo,ready.hi⟩
    have steps := HonestPair.bbsSteps e S w (recipeBbs p.digest) σ (layout p i M 0) adm
    rw [prEvent_map]
    refine (HonestPair.publicTest V σ W steps (fun z => good (i,z)) ?_).trans
      (abort_rebuilt S w _ σ adm prior (cover i))
    intro z hz o ho
    obtain ⟨stable,foot⟩ := HonestPair.replayed V σ (steps z hz)
    exact ⟨⟨i,_,o,rfl,ho,rfl,rfl,rebuilt_fields S w (recipeBbs p.digest) σ hz ho⟩,
      stable.1,foot⟩
  have bound := BbsDraw.single p.gen p.domain p.x M (bAfter p M draw e σ)
    good p.x_ne num _ cond
  rw [bView,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans bound
  intro z hz h
  cases z with
  | none => exact False.elim h
  | some t => exact hz ⟨h.2.2.2.1,_,rfl,h.2.2.2.2⟩

end Bbs

section Ps
variable [DecidableEq (PSDate.Address GT 6 2 1)] (τ : PTable GT)

theorem psPublic (ready : DateReady p M) :
    Pr{let z ← pView p M draw e base τ}[pPass (pPublic p) (M 0) z ∧ Kept τ z.2.2] = 1 := by
  rw [pView,prEvent_map]
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [signPs,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨sk,_,u,_,n,_,result,hr,rfl⟩ := hz
  let C := pp p (PS.publicKey p.bp₂ sk)
  let w := C.issuedHolder base M sk u
  let W := C.rebuilt e p.cyclic w (pluginNonce n) (recipePs p.digest) τ
  have ok := C.issuedValid e base M ready.lo ready.hi sk u
  have steps := HonestPair.psSteps e C p.cyclic w (pluginNonce n) (recipePs p.digest) τ ok
  have law := (HonestPair.completeness (C.setting e) τ (packetOf <$> W) steps).2.1
  erw [law,support_map] at hr
  obtain ⟨r,hr,rfl⟩ := hr
  rw [support_map] at hr
  obtain ⟨z,hz,rfl⟩ := hr
  obtain ⟨parts,o,ho,key,nonce,shown,dg,_⟩ :=
    HonestPair.psParts e C p.cyclic w (pluginNonce n) (recipePs p.digest) τ ok hz
  obtain ⟨stable,foot⟩ := HonestPair.replayed (C.setting e) τ parts
  refine ⟨⟨o.1,?_,?_,rfl,key,nonce,shown,?_⟩,stable.1,foot⟩
  · simp only [packetOf,ho,Option.map_some]
  · simp only [packetOf,ho,Option.map_some]
  · exact dg

end Ps

/-- Readiness for the public choice charges only old BBS core cells. -/
def Available (m : ℕ) : Start GT → Prop
  | .bbs σ => Bm p.gen p.domain M ≠ 0 ∧ ∃ old : Finset BbsDate.Addresses,
      old.card ≤ m ∧ ∀ i, CoreCover (input p i M 0) σ old
  | .ps _ => True

variable [DecidableEq GT] [DecidableEq (PSDate.Address GT 6 2 1)]

theorem choice (ready : DateReady p M)
    (m : ℕ) (start : Start GT) (prior : Available p M m start) :
    Pr{let z ← present draw e base p M start}[¬ pass (label p (M 0) start) z] ≤
      failure m start := by
  cases start with
  | bbs σ =>
    obtain ⟨num,old,sz,h⟩ := prior
    have bound := bbsPublic p M draw e σ ready num old h
    rw [add_left_comm] at bound
    rw [present,prEvent_map]
    refine (prEvent_mono _ _ _ ?_).trans (bound.trans ?_)
    · exact fun _ reject ok => reject ok.1
    · exact add_le_add (ENNReal.div_le_div_right (by exact_mod_cast sz) _)
        ((add_le_add le_rfl le_self_add).trans (DatePm.six 2 (by decide)))
  | ps τ =>
    rw [present,prEvent_map,prEvent_not_eq_one_sub]
    change 1 - Pr{let z ← pView p M draw e base τ}[pPass (pPublic p) (M 0) z] ≤ 0
    apply tsub_nonpos.mpr
    exact (psPublic p M draw e base τ ready).symm.trans_le
      (prEvent_mono _ _ _ (fun _ ok => ok.1))

end DeviceBinding.DateComparison.Six.LocalCompletion
