-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import OperationalFullSourceReader
import SchemaPublicSourceAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget Export : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]

/-- Bound the original wire execution with staged credential and device
    reads. The interpretation supplies the typed source operands from a
    successful exported result at the actual acquired byte tables. The
    selected read and freshness target follow from those operands. -/
theorem provisioned_public_schema_staged_source_authentication
    (setup : SchemaRegistrationInput base template)
    (family : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (family d a).nonceBytes n = (family 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (program : ∀ d a, (family d a).issuerModel.PK → Nonce → ByteArray → StagedFullSourceProgram Export)
    (target : Export → ByteArray)
    {Bls Tom E2 SourceGT : Type}
    (fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (deployment : PublicSchemaSourceDeployment (profile := profile) setup family credentials fixed)
    (fields : ∀ d a (k : K) n table shake raw out,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      let run := program d a ((family d a).issuerModel.pk k) n raw
      run.registered = true → run.finish (run.fixedAcquire table shake) = some out →
      Nonempty (OriginalAcceptedSource (deployment.binding d a) ((family d a).issuerModel.pk k) n
        (raw, publishedRowsAt (fun input => (fullEnvelopePlan credentials base.scope.pluginIds input).getD []) table shake raw)
        table shake (target out)))
    (pre : ∀ d a, (family d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup family pad valid bitsMatch paramsMatch credentials
      (fun d a pk n raw => (program d a pk n raw).readTarget target)
      pre wallet fallback qH qG s ht hx T U hb V := by
  apply provisioned_public_schema_raw_read_authentication (profile := profile) setup family
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts
    (fun d a pk n raw => (program d a pk n raw).readTarget target) _
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V
  intro d a k n table shake wire message schemaReply provisioned accepted
  let run := program d a ((family d a).issuerModel.pk k) n wire
  change evalVerifierReads table shake (run.readTarget target) = some message at accepted
  rw [run.readTarget_eval target table shake] at accepted
  split at accepted
  · rename_i registered
    obtain ⟨out, returned, rfl⟩ := Option.map_eq_some_iff.mp accepted
    obtain ⟨source⟩ := fields d a k n table shake wire out schemaReply provisioned registered returned
    exact source.reads_original_wire valid a (requestWithProvisionedDomain_hash (setup.withDigest d).requestBase a) provisioned
  · cases accepted

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_public_schema_staged_source_authentication
