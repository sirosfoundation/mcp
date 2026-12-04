-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RandomConfiguredReadAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K Bls Tom SourceG2 SourceGT PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

local notation "SourceInputs" => RetainedSourceInputs Bls Tom SourceG2 SourceGT PairingTarget limbs base.transfer.reps
local notation "PrepareSource" =>
  family.issuerModel.PK → Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option SourceInputs)

/-- The interpreted selected source recheck. Preparation supplies the
    original operands and public replies. The verifier then evaluates its
    own guards, pairing, proof challenge and four device equation families. -/
noncomputable def retainedSourceRead (prepare : PrepareSource) (width : Nat)
    (pk : family.issuerModel.PK) (n : Nonce) (raw : BbsEphRawPresentation) :
    OracleComp VerifierReads (Option ByteArray) := by
  classical
  exact do
    let input ← prepare pk n raw
    pure (input.bind (fun x => if x.Checks width then some x.link.message else none))

omit [DecidableEq PairingTarget] in
/-- Success is obtained by running the local source checks, and fixes the
    returned target to their actual link message. -/
theorem retainedSourceRead_spec (prepare : PrepareSource) (width : Nat)
    (pk : family.issuerModel.PK) (n : Nonce) (raw : BbsEphRawPresentation)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (message : ByteArray) :
    evalVerifierReads table sh (family.retainedSourceRead prepare width pk n raw) = some message ↔
      ∃ input : SourceInputs, evalVerifierReads table sh (prepare pk n raw) = some input ∧
        input.Checks width ∧ input.link.message = message := by
  classical
  let result := evalVerifierReads table sh (prepare pk n raw)
  have read_eq : evalVerifierReads table sh (family.retainedSourceRead prepare width pk n raw) =
      result.bind (fun x => if x.Checks width then some x.link.message else none) := by
    simp only [retainedSourceRead, evalVerifierReads, simulateQ_bind, simulateQ_pure, result]
    rfl
  rw [read_eq]
  change result.bind _ = some message ↔ ∃ input : SourceInputs, result = some input ∧
    input.Checks width ∧ input.link.message = message
  cases result with
  | none => simp
  | some input =>
    by_cases h : input.Checks width
    · simp [Option.bind, h]
    · simp [Option.bind, h]

/-- A field-by-field reading relation, before any source equation is tested.
    This relation compares a prepared result on the actual public tables to
    canonical frames, the configured issuer, and registered reply meanings. -/
def RetainedSourceAlignment (prepare : PrepareSource) (valid : base.transfer.Valid) (width : Nat) : Prop :=
  ∀ k n table sh raw log input,
    evalVerifierReads table sh (prepare (family.issuerModel.pk k) n raw) = some input →
    ∃ alignment : family.SourceSelectedPairAlignment (profile := profile) valid k width n table sh raw log
        Bls Tom SourceG2 SourceGT,
      alignment.toRetainedSourceInputs = input

/-- Inclusion follows by evaluating each source check and transporting its
    derived equation. The original source target is the retained message
    by the registered byte reader, so freshness is used at that message. -/
theorem retainedSourceRead_sound (prepare : PrepareSource) (valid : base.transfer.Valid) (width : Nat)
    (alignment : family.RetainedSourceAlignment (profile := profile) prepare valid width)
    (k : K) (n : Nonce) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (raw : BbsEphRawPresentation) (log : SigningLog) (message : ByteArray)
    (accept : evalVerifierReads table sh
      (family.retainedSourceRead prepare base.transfer.bx (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    family.selectedPhysicalScore (profile := profile) valid k width n
      (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw, log) =
      true := by
  obtain ⟨input, prepares, checked, messageEq⟩ :=
    (family.retainedSourceRead_spec prepare base.transfer.bx (family.issuerModel.pk k) n raw table sh message).mp accept
  obtain ⟨agree, matched⟩ := alignment k n table sh raw log input prepares
  have source : family.SourceSelectedPairMatch (profile := profile) valid k width n table sh raw log
      Bls Tom SourceG2 SourceGT := ⟨agree, matched.symm ▸ checked⟩
  apply family.selectedPhysicalScore_of_observed_source (profile := profile) valid k width n table sh raw log source
  intro out read
  have target := family.linkMessage_of_source_alignment (profile := profile) agree out read
  change agree.toRetainedSourceInputs.link.message = _ at target
  rw [matched, messageEq] at target
  rwa [← target]

variable [SampleableType Nonce]

/-- The interpreted retained source recheck with sampled nonzero P-256
    enrollment and the original physical signer. -/
theorem random_retained_source_read_authentication
    (payload : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (outsideShake : ByteArray → Prefix128)
    (pre : family.issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (d : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (d.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat)
    (prepare : PrepareSource)
    (alignment : family.RetainedSourceAlignment (profile := profile) prepare valid base.layout.deviceAttribute.bits) :
    let signedIndex := base.layout.layout.limbsSignedIndex
    let width := base.layout.deviceAttribute.bits
    let widthAllowed := (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
    let padded := family.paddedVerifier payload false
    let paddedTail := family.paddedParsed payload false
    let P := fun st n Q => padWallet payload (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let draw := Signing.sampleSigningKey P256Scalar
    let g := EnrollmentTrials.average draw (fun d => selectedEnrollmentTrials (profile := profile) base.pedersen
      padded paddedTail family.nonceBytes tomGT tomHT valid width keys d.val outsideShake
      (signingKeyEnrollment base.transfer.bx widthAllowed d) signedIndex pre P fallback T U V base.generators)
    let actual := randomEnrolledReadProgram
      (family.retainedSourceRead prepare base.transfer.bx) widthAllowed outsideShake signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) :=
  family.random_configured_read_authentication (profile := profile) payload valid bitsMatch paramsMatch outsideShake pre wallet
    fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
    (family.retainedSourceRead prepare base.transfer.bx)
    (family.retainedSourceRead_sound (profile := profile) prepare valid base.layout.deviceAttribute.bits alignment)


end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.retainedSourceRead_spec
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.retainedSourceRead_sound
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.random_retained_source_read_authentication
