-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ConcreteSelectedReadVerifier
import DeviceBinding.DomainSetupBudget
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

/-- The three actual issuer-domain SHA reads keep the configured reader's
    value in every registered fork when the original setup provisions it
    from that public table and exact issuer address. -/
theorem configuredDomain_of_public_setup_replay {r : BbsEphRequest limbs coreCount L}
    (out : BbsEphOutput r) (fits : limbs * r.transfer.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (seeds : SeedTable) (world : World limbs r.transfer.reps)
    (provisioned : r.hashToScalar bbsDomainDst
      (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) =
      some (run (issuerDomainRead
        (bytes (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators))) outside)) :
    out.bbs.statement.domain = run (issuerDomainRead
      (bytes (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators)))
      (sha (bbsOutside outside seeds) world) := by
  rw [issuerDomainRead_fixed, issuerDomain_replay fits]
  rw [issuerDomainRead_fixed] at provisioned
  exact (out.configuredDomain_eq_iff _).mp provisioned

/-- Average the selected raw verifier inequality over the actual nonzero
    P-256 enrollment draw. The source verifier can perform further public
    reads and is linked on that same trial's accepted and fresh traces. -/
theorem random_configured_read_authentication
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
    (read : family.issuerModel.PK → Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option ByteArray))
    (included : ∀ k n table sh raw log m,
      evalVerifierReads table sh (read (family.issuerModel.pk k) n raw) = some m →
      Signing.MessageFresh log m →
      family.selectedPhysicalScore (profile := profile) valid k base.layout.deviceAttribute.bits n
        (fixedObservation (profile := profile) base.pedersen (family.verifier n) table sh (family.parsed n) raw, log) =
        true) :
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
    let actual := randomEnrolledReadProgram read widthAllowed outsideShake signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro signedIndex width widthAllowed padded paddedTail
  let selected := fun k n => family.selectedPhysicalScore (profile := profile) valid k width n
  exact random_enrolled_read_authentication (profile := profile) base.pedersen family.verifier padded payload
    family.parsed selected paddedTail family.nonceBytes
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    tomGT tomHT valid width read widthAllowed outsideShake signedIndex pre wallet fallback
    qH qG s signBudget shaBudget shakeBudget ht hx T U hb V base.generators (family.paddedGenerators payload false)
    (fun n o _ => family.paddedDomOK payload false n o)
    (fun n o _ => family.paddedCoreDecoded payload false n o)
    (fun _ n o _ _ => family.paddedPositions payload false n o)
    (fun k n => family.paddedFramed (profile := profile) payload false valid k width n)
    (fun k n => family.paddedFixedScore_readerOnly (profile := profile) payload valid k width n)
    included

/-- Actual selected registered verification at a sampled enrollment key. -/
theorem random_concrete_selected_read_authentication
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
    (ht hx T U hb V : Nat) :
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
      (family.concreteSelectedReadVerifier (profile := profile) valid width) widthAllowed outsideShake signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) :=
  family.random_configured_read_authentication (profile := profile) payload valid bitsMatch paramsMatch outsideShake pre wallet
    fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
    (family.concreteSelectedReadVerifier (profile := profile) valid base.layout.deviceAttribute.bits)
    (family.concreteSelectedReadVerifier_sound (profile := profile) valid · base.layout.deviceAttribute.bits)

/-- An accepted source trace supplies the matched component record and the
    exact retained target. Freshness is checked by the actual game. -/
theorem random_matched_source_read_authentication
    {Bls Tom SourceG2 SourceGT : Type}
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
    (read : family.issuerModel.PK → Nonce → BbsEphRawPresentation → OracleComp VerifierReads (Option ByteArray))
    (matched : ∀ k n table sh raw log m,
      evalVerifierReads table sh (read (family.issuerModel.pk k) n raw) = some m →
      ∃ _source : family.SourceSelectedPairMatch (profile := profile) valid k base.layout.deviceAttribute.bits
          n table sh raw log Bls Tom SourceG2 SourceGT,
        ∀ out, family.readRaw n raw = some out → m = innerMessage base.pedersen (family.decoded n) out) :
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
    let actual := randomEnrolledReadProgram read widthAllowed outsideShake signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) :=
  family.random_configured_read_authentication (profile := profile) payload valid bitsMatch paramsMatch outsideShake pre wallet
    fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V read
    (fun k n table sh raw log m accepted fresh => by
      obtain ⟨source, sameMessage⟩ := matched k n table sh raw log m accepted
      apply family.selectedPhysicalScore_of_observed_source (profile := profile) valid k base.layout.deviceAttribute.bits
        n table sh raw log source
      intro out decoded
      rwa [← sameMessage out decoded])

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.configuredDomain_of_public_setup_replay
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.random_configured_read_authentication
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.random_concrete_selected_read_authentication
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.random_matched_source_read_authentication
