-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ConfiguredRawAuthentication
import DeviceBinding.LazyEnrolledAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

/-- The pinned one-pass client with the configured full read-or-reject
    score at the original wallet output and physical signing log. -/
noncomputable def lazyFullProgram (valid : base.transfer.Valid) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (issuedLimbs : List Nat)
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) : OracleComp Raw Bool := do
  let Q := secret • p256Generator
  let k ← liftComp family.issuerModel.keyGen Raw
  let z ← liftComp (preNonceDraw family.issuerModel k Q base.layout.layout.limbsSignedIndex issuedLimbs pre
    (Nonce := Nonce)) Raw
  let v := family.verifier z.2
  originalRawScore (profile := profile) base.pedersen v secret outsideShake (family.parsed z.2)
    (wallet z.1.1 z.2 Q) [] (family.rawScore (profile := profile) valid k base.layout.deviceAttribute.bits z.2)

theorem lazyFullProgram_eq (valid : base.transfer.Valid) (secret : P256Scalar)
    (outsideShake : ByteArray → Prefix128) (issuedLimbs : List Nat)
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) :
    family.lazyFullProgram (profile := profile) valid secret outsideShake issuedLimbs pre wallet =
      enrolledRawScore (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes
        tomGT tomHT valid base.layout.deviceAttribute.bits secret outsideShake base.layout.layout.limbsSignedIndex
        issuedLimbs pre wallet [] := by
  unfold lazyFullProgram enrolledRawScore
  apply bind_congr
  intro k
  apply bind_congr
  intro z
  exact congrArg (originalRawScore (profile := profile) base.pedersen (family.verifier z.2)
    secret outsideShake (family.parsed z.2) (wallet z.1.1 z.2 (secret • p256Generator)) [])
    (funext fun trace => (family.score_eq (profile := profile) valid k base.layout.deviceAttribute.bits z.2 trace).symm)

/-- Apply the exact pinned six-game bound with one ordinary lazy public SHA
    oracle to the configured actual read-or-reject full verifier. -/
theorem lazy_enrolled_full_bound
    (valid : base.transfer.Valid) (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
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
    (ht hx T U hb V : Nat) :
    let signedIndex := base.layout.layout.limbsSignedIndex
    let width := base.layout.deviceAttribute.bits
    let cost := qH + registeredVerifierShaCharge profile limbs base.transfer.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := family.issuerModel) keys Q signedIndex enrollment.issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) base.pedersen family.verifier family.parsed
      (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) base.pedersen family.verifier family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) base.pedersen (family.verifier z.2.2.2) tomGT tomHT valid
      z.2.1 width (family.nonceBytes z.2.2.2) (bbsOutsideBytes z.1) outsideShake (family.parsed z.2.2.2)
      (wallet z.2.2.1.1 z.2.2.2) secret fallbackMessage
    let ext := $ᵗ (↥keys → BindingDigest)
    let game := fun x => registeredEnrollmentGames (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes tomGT tomHT valid
      width (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet [] T U V base.generators
    let actual := family.lazyFullProgram (profile := profile) valid secret outsideShake enrollment.issuedLimbs pre wallet
    let e := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let loss := scarcityAllowance limbs base.transfer.reps base.transfer.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs base.transfer.reps (Fintype.card (PARoles profile)) ht hx T U
    let localLoss :=
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [tomGT,tomHT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [base.pedersen.Y0,base.pedersen.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 localLoss).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
       (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
       ((min 1 loss).toReal + (bbsAllowance (cost+cost) hb V).toReal) + e / (2^128 : Nat)) := by
  intro signedIndex width cost
  obtain ⟨footprint, bound⟩ := lazy_enrolled_authentication (profile := profile) base.pedersen
    family.verifier family.parsed family.nonceBytes
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    tomGT tomHT valid width secret nonzero outsideShake enrollment signedIndex pre wallet fallbackMessage
    qH qG s signBudget shaBudget shakeBudget ht hx T U hb V base.generators family.generators
    (fun n o _ => family.domOK n o) (fun n o _ => family.coreDecoded n o) family.positions
    (fun k n => family.framed (profile := profile) valid k width n)
  refine ⟨footprint, fun keys incl => ?_⟩
  intro Q Z setup run coeffs strong ext game actual e loss localLoss
  have rate : e = (adv (Prod.fst <$> runPublic
      (enrolledRawScore (profile := profile) base.pedersen family.verifier family.parsed family.nonceBytes
        tomGT tomHT valid width secret outsideShake signedIndex enrollment.issuedLimbs pre wallet []) (fun _ => none))).toReal :=
    congrArg (fun (P : OracleComp Raw Bool) => (adv (Prod.fst <$> runPublic P (fun _ => none))).toReal)
      (family.lazyFullProgram_eq (profile := profile) valid secret outsideShake enrollment.issuedLimbs pre wallet)
  rw [rate]
  exact bound keys incl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.lazyFullProgram_eq
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.lazy_enrolled_full_bound
