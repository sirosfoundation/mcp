-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import ConfiguredStagedSourceReader
import StagedSourceAuthentication
import SchemaFixedRawFamily

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
namespace FixedSchemaRawSetup

open OracleComp OracleSpec SharedShaXmd ShakeFork Socket AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {setup : SchemaRegistrationInput base template}
variable {State Nonce PairingTarget Bls Tom E2 SourceGT : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget]

/-- Supply the original field evaluator with the same registered request,
    sampled verifier nonce, input wire bytes and acquired public rows. -/
noncomputable def registeredStagedProgram (fixed : FixedSchemaRawSetup setup Nonce PairingTarget)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emitFields : AnnexPresentationRequest → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (d : BindingDigest) (a : Nat) (n : Nonce) (input : ByteArray) :
    StagedFullSourceProgram DecodedOriginalExport :=
  let registration := ((fixed.family d a).registration.atNonce (fixed.nonce n))
  registeredStagedAcl2Export registration attrs input (emitFields ((setup.withDigest d).request.atNonce (fixed.nonce n)) input)

/-- The selected result is the source's exact target on the finite
    acquired tables at the actual named request and sampled nonce. -/
theorem registeredStagedProgram_target_eval
    (fixed : FixedSchemaRawSetup setup Nonce PairingTarget)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emitFields : AnnexPresentationRequest → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (d : BindingDigest) (a : Nat) (n : Nonce) (input : ByteArray)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    let run := fixed.registeredStagedProgram attrs emitFields d a n input
    evalVerifierReads table shake (run.readTarget DecodedOriginalExport.target) =
      (emitFields ((setup.withDigest d).request.atNonce (fixed.nonce n)) input
        (run.fixedAcquire table shake)).readOriginalTarget := by
  intro run
  have registered : run.registered = true := rfl
  rw [run.readTarget_eval, ite_eq_left registered]
  exact DecodedOriginalExport.target_read _

variable [DecidableEq PairingTarget] [SampleableType Nonce]

/-- The bound on this constructed source schedule fixes the registered key
    and honest signer, evaluates the exact source target row, and computes
    every public query from the original request, proof and prior replies.
    The accepted-field interpretation consumes the source export at those
    retained tables. -/
theorem provisioned_registered_staged_source_authentication
    (fixed : FixedSchemaRawSetup setup Nonce PairingTarget)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emitFields : AnnexPresentationRequest → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (interpretation : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L)
    (binding : (fixed.family 0 0).OriginalSourceBinding (profile := profile) [registeredSourceCredentialConfig base] interpretation)
    (fields : ∀ d a (k : Unit) n table shake raw out,
      table setup.address = d →
      a = bbsScalarView (toFieldWord (fixedExpand table (bytes (configuredDomainPayload (setup.withDigest d).requestBase)) issuerDomainTag)) →
      let run := fixed.registeredStagedProgram attrs emitFields d a n raw
      run.registered = true → run.finish (run.fixedAcquire table shake) = some out →
      Nonempty (OriginalAcceptedSource ((fixed.sourceDeployment [registeredSourceCredentialConfig base] interpretation binding).binding d a)
        ((fixed.family d a).issuerModel.pk k) n
        (raw, publishedRowsAt (fun input => (fullEnvelopePlan [registeredSourceCredentialConfig base] base.scope.pluginIds input).getD [])
          table shake raw) table shake out.target))
    (pre : ∀ d a, (fixed.family d a).issuerModel.PK → P256Point →
      OracleComp (unifSpec + SignSpec BLSScalar BlsG1 L) State)
    (wallet : BindingDigest → State → Nonce → P256Point → OracleComp Client ByteArray) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator))
      (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d (k : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet d st n (k.val • p256Generator))
      clientShaCharge qH)
    (shakeBudget : ∀ d (k : EnrollmentSecret) st n, IsQueryBoundP (wallet d st n (k.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) :
    schemaPublicRawAuthenticationBound (profile := profile) setup fixed.family pad valid bitsMatch paramsMatch [registeredSourceCredentialConfig base]
      (fun d a _ n raw => (fixed.registeredStagedProgram attrs emitFields d a n raw).readTarget DecodedOriginalExport.target)
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_public_schema_staged_source_authentication (profile := profile) setup fixed.family pad
    valid bitsMatch paramsMatch fixed.sameNonce [registeredSourceCredentialConfig base] binding.scope.disclosureCounts
    (fun d a _ n raw => fixed.registeredStagedProgram attrs emitFields d a n raw) DecodedOriginalExport.target
    interpretation (fixed.sourceDeployment [registeredSourceCredentialConfig base] interpretation binding) fields
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end FixedSchemaRawSetup
end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.provisioned_registered_staged_source_authentication

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.FixedSchemaRawSetup.registeredStagedProgram_target_eval
