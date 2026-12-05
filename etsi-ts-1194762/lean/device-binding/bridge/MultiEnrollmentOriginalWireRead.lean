-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MultiEnrollmentSelectedRead
import OriginalAcceptedSourceRead

/-! # The public account guard on the original raw presentation

The wire verifier obtains the same disclosure rows by public SHA reads as the
original selected verifier. It checks the account before the selected BBS and
EPH read can return a signing target. A deployment with additional source
vetoes can apply the same guard to its source reader.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript
open AuxiliaryXmd

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K Bls Tom E2 SourceGT PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)
variable (policy : PublicAccountPolicy L) (configs : List FullEnvelopeCredentialConfig)

private def originalAccountPlan (base : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) (raw : ByteArray) : List (List ByteArray) :=
  (fullEnvelopePlan configs base.scope.pluginIds raw).getD []

local notation "plan" => originalAccountPlan base configs
local notation "positions" => List.map FullEnvelopeCredentialConfig.disclosedIndexes configs
local notation "envelope" => originalSourceEnvelope base configs

/-- Read the original wire, publish its actual mapped disclosure rows, and
return the selected target only if its signed selector matches the account. -/
noncomputable def originalAccountWireSelectedRead (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) : ByteArray → OracleComp VerifierReads (Option ByteArray) :=
  readAfterDisclosurePublication plan Prod.mk
    (family.accountDecoratedWireRead (profile := profile) policy envelope positions n valid
      base.layout.deviceAttribute.bits pk)

/-- The gate on the fixed public tables uses exactly the published rows from
the given original bytes. -/
def originalWireAccountGuardAt (n : Nonce) (table : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) (raw : ByteArray) : Bool :=
  family.selectedWireAccountGuard policy envelope positions n (raw, publishedRowsAt plan table sh raw)

/-- The policy neither supplies a target nor changes it. On the same public
tables a successful guarded read is precisely the ordinary selected read
with a successful account check on its published disclosure row. -/
theorem originalAccountWireSelectedRead_eq_some_iff (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) (table : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) (raw message : ByteArray) :
    evalVerifierReads table sh (family.originalAccountWireSelectedRead (profile := profile) policy configs valid pk n raw)
      = some message ↔
      family.originalWireAccountGuardAt policy configs n table sh raw = true ∧
      evalVerifierReads table sh (family.originalWireSelectedRead (profile := profile) configs valid pk n raw) = some message := by
  rw [originalAccountWireSelectedRead, originalWireSelectedRead, evalReadAfterDisclosurePublication,
    evalReadAfterDisclosurePublication]
  exact family.accountDecoratedWireRead_eq_some_iff (profile := profile) policy envelope positions n valid
    base.layout.deviceAttribute.bits pk table sh (raw, publishedRowsAt plan table sh raw) message

/-- An accepted guarded raw byte read satisfies the registered score of the
same padded account verifier, with the original physical freshness check. -/
theorem originalAccountWireSelectedRead_sound (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (k : K) (n : Nonce) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : ByteArray)
    (log : SigningLog) (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.originalAccountWireSelectedRead (profile := profile)
      policy configs valid (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    let parsed := family.accountPaddedWireParsed policy envelope positions n pad
    let wire := (raw, publishedRowsAt plan table sh raw)
    let obs := fixedObservation (profile := profile) base.pedersen v table sh parsed (wire, padAnswer table pad)
    registeredScore (profile := profile) base.pedersen v tomGT tomHT valid k base.layout.deviceAttribute.bits
      (family.nonceBytes n) (obs, log) = true := by
  rw [originalAccountWireSelectedRead, evalReadAfterDisclosurePublication] at accepted
  exact family.accountDecoratedWireRead_padded_sound (profile := profile) policy envelope positions n pad
    valid base.layout.deviceAttribute.bits k table sh (raw, publishedRowsAt plan table sh raw) log message accepted fresh

/-- Apply the same gate to a full source verifier with independent vetoes.
The original byte string is passed through untouched. -/
noncomputable def guardOriginalSourceAccount (n : Nonce) (read : ByteArray → OracleComp VerifierReads (Option ByteArray)) :
    ByteArray → OracleComp VerifierReads (Option ByteArray) :=
  readAfterDisclosurePublication plan Prod.mk (fun wire =>
    if family.selectedWireAccountGuard policy envelope positions n wire then read wire.1 else pure none)

omit [DecidableEq PairingTarget] in
theorem guardOriginalSourceAccount_eq_some_iff (n : Nonce)
    (read : ByteArray → OracleComp VerifierReads (Option ByteArray)) (table : ByteArray → BindingDigest)
    (sh : ByteArray → Prefix128) (raw message : ByteArray) :
    evalVerifierReads table sh (family.guardOriginalSourceAccount policy configs n read raw) = some message ↔
      family.originalWireAccountGuardAt policy configs n table sh raw = true ∧
      evalVerifierReads table sh (read raw) = some message := by
  rw [guardOriginalSourceAccount, evalReadAfterDisclosurePublication]
  change evalVerifierReads table sh (if family.originalWireAccountGuardAt policy configs n table sh raw
    then read raw else pure none) = some message ↔ _
  cases family.originalWireAccountGuardAt policy configs n table sh raw <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, evalVerifierReads, simulateQ_pure, reduceCtorEq,
      false_and, true_and, eq_self]

variable {family configs}
variable {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L}

/-- A same-run source projection gives selected-reader inclusion for deployments
that run the concrete account gate. Guard success follows from execution of
the guarded byte program, independently of the source projection. -/
theorem sourceUnsigned_accountOriginalWireSelected_of_projection
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    (pk : family.issuerModel.PK) (n : Nonce) (raw : ByteArray)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (log : SigningLog)
    (read : ByteArray → OracleComp VerifierReads (Option ByteArray))
    (projects : ∀ message, evalVerifierReads table sh (read raw) = some message →
      Nonempty (OriginalAcceptedSource binding pk n (raw, publishedRowsAt plan table sh raw) table sh message))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag))) :
    sourceUnsigned log (evalVerifierReads table sh (family.guardOriginalSourceAccount policy configs n read raw)) = true →
      sourceUnsigned log (evalVerifierReads table sh
        (family.originalAccountWireSelectedRead (profile := profile) policy configs valid pk n raw)) = true := by
  intro hwin
  cases hread : evalVerifierReads table sh (family.guardOriginalSourceAccount policy configs n read raw) with
  | none => simp [hread, sourceUnsigned] at hwin
  | some message =>
    obtain ⟨guard, accepted⟩ := (family.guardOriginalSourceAccount_eq_some_iff policy configs n read table sh raw message).mp hread
    obtain ⟨source⟩ := projects message accepted
    have selected := source.reads_original_wire valid domain installed setupWord
    have exactTarget := (family.originalAccountWireSelectedRead_eq_some_iff (profile := profile)
      policy configs valid pk n table sh raw message).mpr ⟨guard, selected⟩
    rw [exactTarget]
    simpa only [hread] using hwin

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
