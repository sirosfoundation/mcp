-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import MultiEnrollmentOriginalWireRead

/-! # The registered account OCTETS on the selected original credential

The account name and its signed position are fixed by the authorized account
registration. The wire veto compares the literal registered OCTETS at that
position on the same credential selected by the registered byte reader. The
separate scalar guard compares the mapped disclosure to the actual account
label supplied by the shared SHA setup. This also rejects a different word
whose mapped scalar happens to coincide with the registered label.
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

/-- Read the original disclosed OCTETS at the configured signed index of the
selected credential. Index absence and presentation parse failure give none. -/
def selectedAccountOctets (base : BbsEphRequest limbs coreCount L) (index : Fin L)
    (raw : ByteArray) : Option Octets := do
  let presentation ← readAnnexPresentation base.scope.disclosureCounts base.scope.pluginIds raw
  let credential ← presentation.credentials[base.layout.credentialIndex]?
  let (_, word) ← (base.scope.disclosureIndexes.zip credential.disclosed).find? fun (entry : Fin L × Octets) => entry.1 == index
  pure word

/-- The word lookup reads the credential of the same original decorated parse. -/
theorem selectedAccountOctets_of_decorated {r : BbsEphRequest limbs coreCount L}
    {positions : DisclosurePositions} {raw : DecoratedRawPresentation}
    (selected : DecoratedBbsEphRead r positions raw) (index : Fin L) :
    selectedAccountOctets r index raw.1.presentation =
      ((r.scope.disclosureIndexes.zip selected.credential.disclosed).find? (fun (entry : Fin L × Octets) => entry.1 == index)).map Prod.snd := by
  unfold selectedAccountOctets
  rw [selected.presentationRead]
  change (do
    let credential ← selected.readback.credentials[r.layout.credentialIndex]?
    let (_, word) ← (r.scope.disclosureIndexes.zip credential.disclosed).find? fun (entry : Fin L × Octets) => entry.1 == index
    pure word) = _
  rw [selected.selectedAt]
  change (do
    let (_, word) ← (r.scope.disclosureIndexes.zip selected.credential.disclosed).find? fun (entry : Fin L × Octets) => entry.1 == index
    pure word) = _
  cases (r.scope.disclosureIndexes.zip selected.credential.disclosed).find? (fun (entry : Fin L × Octets) => entry.1 == index) <;> rfl

/-- This byte veto is independent of the public table and no oracle read is added. -/
def readRegisteredAccountWord (base : BbsEphRequest limbs coreCount L) (index : Fin L) (word : Octets)
    (read : ByteArray → OracleComp VerifierReads (Option ByteArray)) (raw : ByteArray) :
    OracleComp VerifierReads (Option ByteArray) :=
  if selectedAccountOctets base index raw = some word then read raw else pure none

theorem readRegisteredAccountWord_eq_some_iff (base : BbsEphRequest limbs coreCount L) (index : Fin L)
    (word : Octets) (read : ByteArray → OracleComp VerifierReads (Option ByteArray))
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw message : ByteArray) :
    evalVerifierReads table sh (readRegisteredAccountWord base index word read raw) = some message ↔
      selectedAccountOctets base index raw = some word ∧ evalVerifierReads table sh (read raw) = some message := by
  by_cases h : selectedAccountOctets base index raw = some word <;>
    simp [readRegisteredAccountWord, h, evalVerifierReads, simulateQ_pure]

variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)
variable (index : Fin L) (word : Octets) (label : BLSScalar) (configs : List FullEnvelopeCredentialConfig)

private def registeredOctetsPlan (base : BbsEphRequest limbs coreCount L)
    (configs : List FullEnvelopeCredentialConfig) (raw : ByteArray) : List (List ByteArray) :=
  (fullEnvelopePlan configs base.scope.pluginIds raw).getD []

local notation "plan" => registeredOctetsPlan base configs
local notation "positions" => List.map FullEnvelopeCredentialConfig.disclosedIndexes configs
local notation "envelope" => originalSourceEnvelope base configs
local notation "policy" => PublicAccountPolicy.mk index label

/-- Selected read after the original raw presentation has been published
with the actual mapped rows. The literal veto uses the untouched bytes. -/
noncomputable def registeredOctetsDecoratedWireRead (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) (wire : DecoratedWire) : OracleComp VerifierReads (Option ByteArray) :=
  readRegisteredAccountWord base index word (fun _ => family.accountDecoratedWireRead (profile := profile)
    policy envelope positions n valid base.layout.deviceAttribute.bits pk wire) wire.1

/-- The actual selected raw verifier checks the literal word and the signed
label supplied by the issuer's public account setup. -/
noncomputable def registeredOctetsSelectedWireRead (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) : ByteArray → OracleComp VerifierReads (Option ByteArray) :=
  readAfterDisclosurePublication plan Prod.mk
    (family.registeredOctetsDecoratedWireRead (profile := profile) index word label configs valid pk n)

/-- An original full source reader can veto a run. Success still requires the
literal selected word and the setup's mapped disclosure, and returns the
source's original signing target. -/
noncomputable def registeredOctetsFullWireRead (n : Nonce)
    (read : ByteArray → OracleComp VerifierReads (Option ByteArray)) : ByteArray → OracleComp VerifierReads (Option ByteArray) :=
  readRegisteredAccountWord base index word (family.guardOriginalSourceAccount policy configs n read)

/-- On the fixed tables the selected read is exactly the original account read
with the additional literal OCTETS check. -/
theorem registeredOctetsSelectedWireRead_eq_some_iff (valid : base.transfer.Valid)
    (pk : family.issuerModel.PK) (n : Nonce) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (raw message : ByteArray) :
    evalVerifierReads table sh (family.registeredOctetsSelectedWireRead (profile := profile)
      index word label configs valid pk n raw) = some message ↔
      selectedAccountOctets base index raw = some word ∧
      evalVerifierReads table sh (family.originalAccountWireSelectedRead (profile := profile)
        policy configs valid pk n raw) = some message := by
  rw [registeredOctetsSelectedWireRead, originalAccountWireSelectedRead, evalReadAfterDisclosurePublication,
    evalReadAfterDisclosurePublication]
  exact readRegisteredAccountWord_eq_some_iff base index word _ table sh raw message

/-- Moving publication to the wallet does not change the selected score. -/
theorem registeredOctetsDecoratedWireRead_sound (valid : base.transfer.Valid)
    (k : K) (n : Nonce) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire : DecoratedWire)
    (log : SigningLog) (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.registeredOctetsDecoratedWireRead (profile := profile)
      index word label configs valid (family.issuerModel.pk k) n wire) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.accountDecoratedWireVerifier policy envelope positions n
    let parsed := family.accountDecoratedWireParsed policy envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen v table sh parsed wire
    family.decoratedWireChecks (profile := profile) v valid base.layout.deviceAttribute.bits (family.nonceBytes n)
      (family.issuerModel.pk k) obs log = true := by
  have ordinary := ((readRegisteredAccountWord_eq_some_iff base index word _ table sh wire.1 message).mp accepted).2
  exact family.accountDecoratedWireRead_sound (profile := profile) policy envelope positions n valid
    base.layout.deviceAttribute.bits k table sh wire log message ordinary fresh

/-- An accepted runtime read has the mapped selector of the same raw word that
the setup registered, and satisfies the padded registered score. -/
theorem registeredOctetsSelectedWireRead_sound (pad : Fin 2 → ByteArray) (valid : base.transfer.Valid)
    (k : K) (n : Nonce) (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : ByteArray)
    (log : SigningLog) (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.registeredOctetsSelectedWireRead (profile := profile)
      index word label configs valid (family.issuerModel.pk k) n raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    let parsed := family.accountPaddedWireParsed policy envelope positions n pad
    let wire := (raw, publishedRowsAt plan table sh raw)
    let obs := fixedObservation (profile := profile) base.pedersen v table sh parsed (wire, padAnswer table pad)
    registeredScore (profile := profile) base.pedersen v tomGT tomHT valid k base.layout.deviceAttribute.bits
      (family.nonceBytes n) (obs, log) = true :=
  family.originalAccountWireSelectedRead_sound (profile := profile) policy configs pad valid k n table sh raw log message
    ((family.registeredOctetsSelectedWireRead_eq_some_iff (profile := profile)
      index word label configs valid (family.issuerModel.pk k) n table sh raw message).mp accepted).2 fresh

/-- Every successful full-source read passes the same literal and mapped
checks, and returns exactly the selected reader's original target. The source
projection carries no account-attribution premise. -/
theorem registeredOctetsFullWireRead_target_of_projection
    {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT PairingTarget L}
    {binding : family.OriginalSourceBinding (profile := profile) configs fixed}
    (pk : family.issuerModel.PK) (n : Nonce) (raw : ByteArray)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128)
    (read : ByteArray → OracleComp VerifierReads (Option ByteArray))
    (projects : ∀ message, evalVerifierReads table sh (read raw) = some message →
      Nonempty (OriginalAcceptedSource binding pk n (raw, publishedRowsAt plan table sh raw) table sh message))
    (valid : base.transfer.Valid) (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (setupWord : domain = bbsScalarView
      (toFieldWord (fixedExpand table (bytes (configuredDomainPayload base)) issuerDomainTag)))
    (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.registeredOctetsFullWireRead index word label configs n read raw) = some message) :
    evalVerifierReads table sh (family.registeredOctetsSelectedWireRead (profile := profile)
      index word label configs valid pk n raw) = some message := by
  obtain ⟨sameWord, guarded⟩ := (readRegisteredAccountWord_eq_some_iff base index word _ table sh raw message).mp accepted
  obtain ⟨sameLabel, sourceRead⟩ := (family.guardOriginalSourceAccount_eq_some_iff policy configs n read table sh raw message).mp guarded
  obtain ⟨source⟩ := projects message sourceRead
  have selected := source.reads_original_wire valid domain installed setupWord
  have account := (family.originalAccountWireSelectedRead_eq_some_iff (profile := profile)
    policy configs valid pk n table sh raw message).mpr ⟨sameLabel, selected⟩
  exact (family.registeredOctetsSelectedWireRead_eq_some_iff (profile := profile)
    index word label configs valid pk n table sh raw message).mpr ⟨sameWord, account⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
