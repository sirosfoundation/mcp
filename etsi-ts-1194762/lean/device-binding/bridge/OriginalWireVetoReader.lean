-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import SchemaPublicSourceAuthentication

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open ShakeFork.Counting AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials ENNReal

/-- Apply the remaining read-only verifier checks before the concrete
    selected read. Only the selected read may supply the signing target. -/
def readWithRemainingVetoes (vetoes : OracleComp VerifierReads Bool)
    (selected : OracleComp VerifierReads (Option ByteArray)) : OracleComp VerifierReads (Option ByteArray) := do
  let pass ← vetoes
  if pass then selected else pure none

theorem readWithRemainingVetoes_eval
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (vetoes : OracleComp VerifierReads Bool) (selected : OracleComp VerifierReads (Option ByteArray)) :
    evalVerifierReads table shake (readWithRemainingVetoes vetoes selected) =
      if evalVerifierReads table shake vetoes then evalVerifierReads table shake selected else none := by
  simp only [readWithRemainingVetoes, evalVerifierReads, simulateQ_bind]
  change evalVerifierReads table shake
    (if evalVerifierReads table shake vetoes then selected else pure none) =
      if evalVerifierReads table shake vetoes then evalVerifierReads table shake selected else none
  split <;> rfl

theorem selected_target_of_readWithRemainingVetoes
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (vetoes : OracleComp VerifierReads Bool) (selected : OracleComp VerifierReads (Option ByteArray))
    {message : ByteArray}
    (accepted : evalVerifierReads table shake (readWithRemainingVetoes vetoes selected) = some message) :
    evalVerifierReads table shake vetoes = true ∧ evalVerifierReads table shake selected = some message := by
  rw [readWithRemainingVetoes_eval] at accepted
  cases h : evalVerifierReads table shake vetoes with
  | false => simp [h] at accepted
  | true => exact ⟨rfl, by simpa [h] using accepted⟩

namespace ConfiguredRawFamily

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {State Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable [SampleableType Nonce]

/-- Run native selected verification and a read-only program for the
    remaining vetoes. Both readers use the original raw payload and
    shared public tables. The numerical claim uses the retained selected
    target when the entire composed verifier passes. -/
theorem provisioned_public_schema_original_wire_with_vetoes_authentication
    (setup : SchemaRegistrationInput base template)
    (family : ∀ d a, ConfiguredRawFamily (requestWithProvisionedDomain (setup.withDigest d).requestBase a)
      (setup.withDigest d).request Nonce K PairingTarget)
    (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer)
    (sameNonce : ∀ d a n, (family d a).nonceBytes n = (family 0 0).nonceBytes n)
    (credentials : List FullEnvelopeCredentialConfig)
    (registeredCounts : credentials.map (·.disclosedIndexes.length) = base.scope.disclosureCounts)
    (vetoes : ∀ d a, (family d a).issuerModel.PK → Nonce → ByteArray → OracleComp VerifierReads Bool)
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
      (fun d a pk n raw => readWithRemainingVetoes (vetoes d a pk n raw)
        ((family d a).originalWireSelectedRead (profile := profile) credentials valid pk n raw))
      pre wallet fallback qH qG s ht hx T U hb V :=
  provisioned_public_schema_raw_read_authentication (profile := profile) setup family
    pad valid bitsMatch paramsMatch sameNonce credentials registeredCounts
    (fun d a pk n raw => readWithRemainingVetoes (vetoes d a pk n raw)
      ((family d a).originalWireSelectedRead (profile := profile) credentials valid pk n raw))
    (fun d a k n table shake raw _ _ _ accepted =>
      (selected_target_of_readWithRemainingVetoes table shake (vetoes d a ((family d a).issuerModel.pk k) n raw)
        ((family d a).originalWireSelectedRead (profile := profile) credentials valid ((family d a).issuerModel.pk k) n raw)
        accepted).2)
    pre wallet fallback qH qG s signBudget shaBudget shakeBudget ht hx T U hb V

end ConfiguredRawFamily

end DeviceBinding.SharedShaReplay.AuxiliaryCommon

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.provisioned_public_schema_original_wire_with_vetoes_authentication
