-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SourceSelectedAuthentication
import DeviceBinding.EnrolledReadVerifier

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

open ShakeFork.Counting AuxiliaryXmd AuxiliaryTrials ENNReal

/-- The probability of fresh accepted source bytes, checked after the
    original wallet with read-only public access, obeys the selected bound.
    The accepted source target must be the retained device signing message. -/
theorem read_only_source_lazy_bound
    {State Bls Tom SourceG2 SourceGT : Type} [SampleableType Nonce]
    (payload : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment base.transfer.bx (secret • p256Generator))
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) (fallbackMessage : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat)
    (read : family.issuerModel.PK → Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option ByteArray))
    (matched : ∀ k n table sh raw log m,
      evalVerifierReads table sh (read (family.issuerModel.pk k) n raw) = some m →
      ∃ _source : family.SourceSelectedPairMatch (profile := profile) valid k base.layout.deviceAttribute.bits
          n table sh raw log Bls Tom SourceG2 SourceGT,
        ∀ out, family.readRaw n raw = some out → m = innerMessage base.pedersen (family.decoded n) out) :
    let signedIndex := base.layout.layout.limbsSignedIndex
    let width := base.layout.deviceAttribute.bits
    let padded := family.paddedVerifier payload false
    let paddedTail := family.paddedParsed payload false
    let P : State → Nonce → P256Point → OracleComp Client (BbsEphRawPresentation × (Fin 2 → Nat)) := fun st n Q => padWallet payload (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := family.issuerModel) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) base.pedersen padded paddedTail
      (bbsOutsideBytes z.1) secret outsideShake P [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) base.pedersen padded family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) base.pedersen (padded z.2.2.2) tomGT tomHT valid
      z.2.1 width (family.nonceBytes z.2.2.2) (bbsOutsideBytes z.1) outsideShake (paddedTail z.2.2.2)
      (P z.2.2.1.1 z.2.2.2) secret fallbackMessage
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) base.pedersen padded paddedTail family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre P [] T U V base.generators
    let actual := enrolledReadVerifier family.issuerModel read secret outsideShake signedIndex
      enrollment.issuedLimbs pre wallet []
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let loss := scarcityAllowance limbs base.transfer.reps base.transfer.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs base.transfer.reps (Fintype.card (PARoles profile)) ht hx T U
    let localLoss :=
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [tomGT,tomHT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [base.pedersen.Y0,base.pedersen.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
    p^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 localLoss).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + p / (2^128 : Nat)) := by
  intro signedIndex width padded paddedTail P cost
  obtain ⟨footprint, bound⟩ := family.selected_lazy_bound (profile := profile) payload valid bitsMatch paramsMatch
    secret nonzero outsideShake enrollment pre wallet fallbackMessage qH qG s
    signBudget shaBudget shakeBudget ht hx T U hb V
  refine ⟨footprint, fun keys incl => ?_⟩
  have selectedBound := bound keys incl
  intro Q Z setup run coeffs strong ext game actual p loss localLoss
  let selected := fun k n => family.selectedPhysicalScore (profile := profile) valid k width n
  let selectedProgram := enrolledScoreProgram (profile := profile) base.pedersen family.verifier family.parsed selected
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []
  let e := (adv (Prod.fst <$> runPublic selectedProgram (fun _ => none))).toReal
  have included := enrolledReadVerifier_le_selected (profile := profile) base.pedersen family.verifier family.parsed read selected
    secret outsideShake signedIndex enrollment.issuedLimbs pre wallet [] (fun k n table sh raw log m accepted fresh => by
      obtain ⟨source, sameMessage⟩ := matched k n table sh raw log m accepted
      apply family.selectedPhysicalScore_of_observed_source (profile := profile) valid k width n table sh raw log source
      intro out decoded
      rwa [← sameMessage out decoded])
  have top : adv (Prod.fst <$> runPublic selectedProgram (fun _ => none)) ≠ ⊤ :=
    lt_top_iff_ne_top.mp ((prEvent_le_one _).trans_lt (by simp))
  have rate : p ≤ e := ENNReal.toReal_mono top included
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg rate (by positivity) (by positivity) selectedBound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.read_only_source_lazy_bound
