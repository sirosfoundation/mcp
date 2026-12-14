-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SchemaPublicSourceAuthentication
import CommonEvidenceReplay

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]

open RegisteredCurves

def registeredBinding {family : ConfiguredRawFamily base template Nonce K PairingTarget}
    {credentials : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
    {fixed : OriginalSourceInterpretation BlsG1 TomSource.Point BlsG2 PairingTarget PairingTarget L}
    (binding : family.OriginalSourceBinding (profile := profile) credentials fixed)
    (registered : fixed = primitives base family.pairing family.bp2 issuer) :
    family.OriginalSourceBinding (profile := profile) credentials
      (primitives base family.pairing family.bp2 issuer) :=
  registered ▸ binding

private theorem fromCheckedRecord {family : ConfiguredRawFamily base template Nonce K PairingTarget}
    {credentials : List FullEnvelopeCredentialConfig} {issuer : BlsG2}
    {fixed : OriginalSourceInterpretation BlsG1 TomSource.Point BlsG2 PairingTarget PairingTarget L}
    (binding : family.OriginalSourceBinding (profile := profile) credentials fixed)
    (registered : fixed = primitives base family.pairing family.bp2 issuer)
    {bls : CommonEvidence.Value → Option BlsG1} {pk : family.issuerModel.PK} {n : Nonce}
    {raw : DecoratedWire} {table : ByteArray → BindingDigest} {shake : ByteArray → Prefix128}
    {P : OracleComp VerifierReads (Option ByteArray)} {input : CommonEvidence.Input} {message : ByteArray}
    (ok : CommonEvidence.check bls (registeredBinding binding registered) pk n raw table shake P input =
      some message) : Nonempty (OriginalAcceptedSource binding pk n raw table shake message) := by
  cases registered
  exact (CommonEvidence.check_source ok).2.2

variable [SampleableType Nonce]

/-- Single-enrollment public-schema bound with a checked original export.
The remaining application premise is that a successful full reader gives
an export accepted at the same target, using the specified representations
and reached hash replies. No source witness, parsed selection or native
acceptance is required from the application. This does not claim that Lean
executes ACL2, or that all exports pass without this correspondence. -/
theorem provisioned_public_schema_checked_evidence_authentication
    (setup : SchemaRegistrationInput base template)
    (sourceFamily : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (sourceFamily d a).nonceBytes n = (sourceFamily 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (readFull : ∀ d a, (sourceFamily d a).issuerModel.PK → Nonce → ByteArray →
      OracleComp VerifierReads (Option ByteArray))
    (fixed : OriginalSourceInterpretation BlsG1 TomSource.Point BlsG2 PairingTarget PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup sourceFamily credentials fixed)
    (issuer : BlsG2)
    (registered : ∀ d a, fixed = primitives (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (sourceFamily d a).pairing (sourceFamily d a).bp2 issuer)
    (bls : CommonEvidence.Value → Option BlsG1)
    (exported : BindingDigest → Nat → K → Nonce → (ByteArray → BindingDigest) →
      (ByteArray → Prefix128) → ByteArray → CommonEvidence.Input)
    (checkedExports : ∀ d a (k : K) n table shake raw message,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      raw.2 = publishedRowsAt
        (fun bytes => (fullEnvelopePlan credentials base.scope.pluginIds bytes).getD []) table shake raw.1 →
      evalVerifierReads table shake (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) = some message →
      CommonEvidence.check bls (registeredBinding (deployment.binding d a) (registered d a))
        ((sourceFamily d a).issuerModel.pk k) n raw table shake
        (readFull d a ((sourceFamily d a).issuerModel.pk k) n raw.1) (exported d a k n table shake raw.1) =
          some message)
    (pre : ∀ d a, (sourceFamily d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup sourceFamily pad valid bitsMatch paramsMatch credentials readFull
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_public_schema_original_source_authentication (profile := profile) setup sourceFamily
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts readFull fixed deployment
    (by
      intro d a k n table shake raw message hit provisioned rows accepted
      exact fromCheckedRecord (deployment.binding d a) (registered d a)
        (checkedExports d a k n table shake raw message hit provisioned rows accepted))
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
