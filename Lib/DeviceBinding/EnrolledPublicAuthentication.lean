-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PublicEnrollmentQuadratic

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Enrolled authentication from the registered verification score on one sampled public SHA table.
The three BBS-side games, strong ECDSA up to sign, both concrete generator-relation games, and all
replay and collision allowances are explicit. The initial physical signing log is empty. -/
theorem enrolled_public_authentication [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := I) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
      (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
      z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
      (wallet z.2.2.1.1 z.2.2.2) secret fallback
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet [] T U V sg
    let e := (adv (ext >>= fun x => (game x).accept)).toReal
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    let localLoss :=
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 localLoss).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  classical
  intro cost
  obtain ⟨footprint,bound⟩ := enrolled_public_kept_bound (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth secret nonzero outsideShake signedIndex enrollment.issuedLimbs pre wallet
    fallback qH s T U V shaBudget signBudget framed
  refine ⟨footprint,fun keys incl => ?_⟩
  intro Q Z setup run coeffs strong ext game e loss localLoss
  have quad := enrolled_public_quadratic (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
    schemaWidth keys secret outsideShake enrollment signedIndex pre wallet [] qH qG shaBudget shakeBudget
    ht hx T U hb V sg hsg domOK coreDecoded positions framed
  have paid := bound keys incl
  let completeRun := (do let x ← ext
                         let r ← issuanceRun (I := I) Q signedIndex enrollment.issuedLimbs pre
                           (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
                             (bbsOutsideBytes x) secret outsideShake wallet [])
                         pure (x,r))
  let check := fun z : (↥keys → BindingDigest) × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V =>
    decide (bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2 ∧
        bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2)
  have joined : check <$> completeRun = (ext >>= fun x => (game x).kept) := by
    simp only [Q,game,registeredEnrollmentGames,routedEnrollmentGames,check,completeRun,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  have bounded : adv (ext >>= fun x => (game x).kept) ≤ localLoss := by
    rw [← joined]
    simp only [adv,prEvent_map,check,decide_eq_true_eq]
    exact paid
  have realBound := ENNReal.toReal_mono (b := min 1 localLoss)
    (lt_top_iff_ne_top.mp ((min_le_left 1 localLoss).trans_lt (by simp))) (le_min (prEvent_le_one _) bounded)
  refine quad.trans ?_
  gcongr

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
