-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import RetainedSourceReadAuthentication
import DeviceBinding.RandomProvisionedAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable (base : BbsEphRequest limbs coreCount L)

/-- The domain address for the registered issuer key, header and generators. -/
def configuredDomainPayload : Octets :=
  bbsDomainPayload base.scope.issuerKey (frameCredentialHeader L base.scope.issuerSchema) base.generators

/-- Configure just the domain reply at its registered address. The exact
    public setup word is selected before issuance in the enrolled program. -/
def requestWithProvisionedDomain (d : Nat) : BbsEphRequest limbs coreCount L :=
  { base with hashToScalar := fun dst payload =>
      if dst = bbsDomainDst ∧ payload = configuredDomainPayload base then some (d : BLSScalar)
      else base.hashToScalar dst payload }

theorem requestWithProvisionedDomain_hash (d : Nat) :
    (requestWithProvisionedDomain base d).hashToScalar bbsDomainDst (configuredDomainPayload base) =
      some (d : BLSScalar) := by
  simp [requestWithProvisionedDomain]

/-- Every actual read in the provisioned family carries the domain
    chosen by the setup call at its unique registered address. -/
theorem provisionedOutput_domain (d : Nat) (out : BbsEphOutput (requestWithProvisionedDomain base d)) :
    out.bbs.statement.domain = (d : BLSScalar) :=
  (out.configuredDomain_eq_iff _).mp (requestWithProvisionedDomain_hash base d)

variable {State Nonce K Bls Tom SourceG2 SourceGT PairingTarget : Type}
variable {template : AnnexPresentationRequest}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]
variable (family : ∀ a, ConfiguredRawFamily (requestWithProvisionedDomain base a) template Nonce K PairingTarget)

local notation "SourceInputs" => RetainedSourceInputs Bls Tom SourceG2 SourceGT PairingTarget limbs base.transfer.reps
/-- The actual public-domain setup and enrolled key draw, followed by
    interpreted preparation and evaluation of the retained source verifier.
    The primitive alignment is required only in the public world which
    selected this issuer domain. -/
theorem provisioned_retained_source_read_authentication
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ a n, (family a).nonceBytes n = (family 0).nonceBytes n)
    (outsideShake : ByteArray → Prefix128)
    (pre : ∀ a, (family a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client BbsEphRawPresentation) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ (k : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat)
    (prepare : ∀ a, (family a).issuerModel.PK → Nonce → BbsEphRawPresentation →
      OracleComp VerifierReads (Option SourceInputs))
    (aligned : ∀ a k n table sh raw log input,
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)) →
      evalVerifierReads table sh (prepare a ((family a).issuerModel.pk k) n raw) = some input →
      ∃ agreement : (family a).SourceSelectedPairAlignment (profile := profile) valid k
          base.layout.deviceAttribute.bits n table sh raw log Bls Tom SourceG2 SourceGT,
        agreement.toRetainedSourceInputs = input) :
    let payload := bytes (configuredDomainPayload base)
    let signedIndex := base.layout.layout.limbsSignedIndex
    let schemaWidth := base.layout.deviceAttribute.bits
    let width := (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
    let issuers := fun a => (family a).issuerModel
    let padded := fun a => (family a).paddedVerifier pad false
    let parsed := fun a => (family a).paddedParsed pad false
    let encodeNonce := (family 0).nonceBytes
    let read := fun a => (family a).retainedSourceRead (prepare a) base.transfer.bx
    let paddedWallet := fun st n Q => padWallet pad (wallet st n Q)
    let roles := Fintype.card (PARoles profile)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs base.transfer.reps
    let publicErr := selectedEnrollmentPublicError limbs base.transfer.reps base.transfer.bc cost roles ht hx T U hb V
    let err := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) + provisionedEnrollmentCollisionLoss limbs cost roles T U V
    let p := (adv (Prod.fst <$> runPublic (randomProvisionedRead payload issuers read width outsideShake
      signedIndex pre wallet) (fun _ => none))).toReal
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let g := EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun k : EnrollmentSecret =>
        (provisionedEnrollmentTrials (profile := profile) base.pedersen payload keys issuers padded parsed encodeNonce
          tomGT tomHT valid schemaWidth k.val outsideShake (signingKeyEnrollment base.transfer.bx width k)
          signedIndex pre paddedWallet fallback T U V base.generators).named)
      p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro payload signedIndex schemaWidth width issuers padded parsed encodeNonce read
  let selected := fun a k n =>
    (family a).selectedPhysicalScore (profile := profile) valid k schemaWidth n
  apply random_provisioned_read_authentication (profile := profile) base.pedersen payload pad
    (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).2
    issuers (fun a => (family a).verifier) (fun a => (family a).parsed)
    padded parsed encodeNonce read selected tomGT tomHT valid schemaWidth width outsideShake
    signedIndex pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
    base.generators (fun a => (family a).paddedGenerators pad false)
    (fun a n o _ => (family a).paddedDomOK pad false n o)
    (fun a n o _ => (family a).paddedCoreDecoded pad false n o)
    (fun a _ n o _ _ => (family a).paddedPositions pad false n o)
  · intro a k n trace accepted
    have accepted' := accepted
    rw [show encodeNonce n = (family a).nonceBytes n from (sameNonce a n).symm] at accepted'
    exact (family a).paddedFramed (profile := profile) pad false valid k schemaWidth n trace accepted'
  · intro a k n table sh raw log _
    rw [show encodeNonce n = (family a).nonceBytes n from (sameNonce a n).symm]
    exact (family a).paddedFixedScore_readerOnly (profile := profile) pad valid k schemaWidth n table sh raw log
  · intro a k n table sh raw log message chosen accepted fresh
    obtain ⟨input, prepares, checked, messageEq⟩ :=
      ((family a).retainedSourceRead_spec (prepare a) base.transfer.bx ((family a).issuerModel.pk k)
        n raw table sh message).mp accepted
    obtain ⟨agree, matched⟩ := aligned a k n table sh raw log input chosen prepares
    have source : (family a).SourceSelectedPairMatch (profile := profile) valid k schemaWidth n table sh raw log
        Bls Tom SourceG2 SourceGT := ⟨agree, matched.symm ▸ checked⟩
    apply (family a).selectedPhysicalScore_of_observed_source (profile := profile) valid k schemaWidth n table sh raw log source
    intro out retained
    have target := (family a).linkMessage_of_source_alignment (profile := profile) agree out retained
    change agree.toRetainedSourceInputs.link.message = _ at target
    rw [matched, messageEq] at target
    rwa [← target]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisionedOutput_domain
#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_retained_source_read_authentication
