-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OriginalAcceptedSourceRead
import SameRunRawReadInclusion
import SchemaPublicSourceAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open AuxiliaryXmd

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget Bls Tom E2 SourceGT : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]

/-- The full source acceptance rate is bounded by the concrete selected
    reader's rate on the same initial schema query, issuer provisioning,
    issuance, original wallet and physical signing log. Its only
    source obligation is the projection at genuine accepted targets. -/
theorem provisioned_public_schema_source_le_original_wire_selected
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (credentials : List FullEnvelopeCredentialConfig)
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup sourceFamily credentials fixed)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (sourceProjections : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw) = some message →
      Nonempty (OriginalAcceptedSource (deployment.binding d a) ((sourceFamily d a).issuerModel.pk k) n
        (raw, publishedRowsAt (fun input => (fullEnvelopePlan credentials base.scope.pluginIds input).getD [])
          table shake raw)
        table shake message))
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) :
    let payload := fun d => bytes (configuredDomainPayload (setup.withDigest d).requestBase)
    let issuers := fun d a => (sourceFamily d a).issuerModel
    let width := (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1.2.1
    let signedIndex := base.layout.layout.limbsSignedIndex
    let selected := fun d a => (sourceFamily d a).originalWireSelectedRead (profile := profile) credentials valid
    let program (read : ∀ d a, (issuers d a).PK → Nonce → ByteArray → OracleComp VerifierReads (Option ByteArray)) :
        OracleComp MixedPublicReads Bool := do
      let d ← MixedPublicReads.query (.inl (.inr setup.address))
      mixedRandomProvisionedRead (payload d) (issuers d) (read d) width signedIndex (pre d) (wallet d)
    adv (runMixedPublic (program readFull) (fun _ => none)) ≤
      adv (runMixedPublic (program selected) (fun _ => none)) := by
  intro payload issuers width signedIndex selected
  apply registeredSchema_read_le_of_sameRun (cfg := base.transfer) setup.address payload issuers readFull selected
    width signedIndex pre wallet
  intro d a k n table shake raw log hit provisioned
  exact sourceUnsigned_originalWireSelected_of_projection
    (binding := deployment.binding d a) ((issuers d a).pk k) n raw table shake log
    (evalVerifierReads table shake (readFull d a ((issuers d a).pk k) n raw))
    (fun m accepted => sourceProjections d a k n table shake raw m hit provisioned accepted)
    valid a (requestWithProvisionedDomain_hash (setup.withDigest d).requestBase a) provisioned

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_public_schema_source_le_original_wire_selected
