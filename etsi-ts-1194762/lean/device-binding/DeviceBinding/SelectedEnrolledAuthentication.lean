-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledPublicAuthentication
import DeviceBinding.SelectedWalletScore

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Transfer the quadratic authentication bound along a one-way event inclusion. The
fresh source probability may replace the selected probability on both sides. -/
theorem authentication_bound_of_event_le {p e C B N : ℝ} (p0 : 0 ≤ p) (included : p ≤ e)
    (c0 : 0 ≤ C) (b0 : 0 ≤ B) (bound : e^2 ≤ C * (B + e / N)) :
    p^2 ≤ C * (B + p / N) := by
  simp only [div_eq_mul_inv] at bound ⊢
  by_cases small : p ≤ C * N⁻¹
  · nlinarith [mul_nonneg p0 (sub_nonneg.mpr small), mul_nonneg c0 b0]
  · have gain : 0 ≤ (e - p) * (e + p - C * N⁻¹) :=
      mul_nonneg (sub_nonneg.mpr included) (by linarith)
    nlinarith

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (original : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (verifier : Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg I pg)

/-- A bound for the selected acceptance event. The two auxiliary replies are computed after
the original wallet returns. They add six SHA charges and leave both signing and SHAKE budgets
unchanged. The source verifier only supplies its pointwise readback of that same output. -/
theorem selected_enrolled_authentication [DecidableEq G1] [DecidableEq Tom]
    (payload : Fin 2 → ByteArray) (originalParsed : ∀ n, ParsedBindingTail pg (original n))
    (selected : I.K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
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
    (framed : ∀ k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ k n table sh o l,
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier n) table sh (parsed n) (o,padAnswer table payload),l) =
      selected k n (fixedObservation (profile := profile) pg (original n) table sh (originalParsed n) o,l)) :
    let P : State → Nonce → P256Point → OracleComp Client (Out × (Fin 2 → Nat)) := fun st n Q => padWallet payload (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := I) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
      (bbsOutsideBytes z.1) secret outsideShake P [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
      z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
      (P z.2.2.1.1 z.2.2.2) secret fallback
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre P [] T U V sg
    let actual := enrolledScoreProgram (profile := profile) pg original originalParsed selected
      secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
    let e := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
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
  intro P cost
  let full : I.K → Nonce → InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog → Bool := fun k n => registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
  obtain ⟨keys,h⟩ := lazy_enrolled_authentication (profile := profile) pg verifier parsed encodeNonce indexFits
    GT HT valid schemaWidth secret nonzero outsideShake enrollment signedIndex pre P fallback (qH+6) qG s
    (fun st n => padWallet_sign payload _ (signBudget st n))
    (fun st n => padWallet_sha payload _ (shaBudget st n))
    (fun st n => padWallet_shake payload _ (shakeBudget st n))
    ht hx T U hb V sg hsg domOK coreDecoded positions framed
  have law := enrolledScore_pad (profile := profile) pg payload original verifier originalParsed parsed selected full
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet [] point
  have prob := law.prEvent_eq (· = true)
  let real := enrolledScoreProgram (profile := profile) pg original originalParsed selected secret outsideShake
    signedIndex enrollment.issuedLimbs pre wallet []
  let augmented := enrolledRawScore (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    secret outsideShake signedIndex enrollment.issuedLimbs pre P []
  change adv (Prod.fst <$> runPublic augmented (fun _ => none)) =
    adv (Prod.fst <$> runPublic real (fun _ => none)) at prob
  refine ⟨keys,fun k incl => ?_⟩
  have step := h k incl
  intro Q Z setup run coeffs strong ext game actual e loss localLoss
  dsimp only [e]
  rw [show (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal =
    (adv (Prod.fst <$> runPublic augmented (fun _ => none))).toReal from (congrArg ENNReal.toReal prob).symm]
  exact step

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
