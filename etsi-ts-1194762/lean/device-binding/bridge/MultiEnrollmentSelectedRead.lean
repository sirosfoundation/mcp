-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedSelectedRead
import DeviceBinding.MultiEnrollmentTargetRead
import DeviceBinding.PresentationMultiEnrollment

/-! # Public account policy for the selected raw credential

The relying party fixes the expected value at a signed disclosure index. The
check uses the selected output of the ordinary decorated byte reader. That
reader checks the reconstructed envelope, reads the original presentation, and
installs the per-output disclosure mapping used in the BBS proof statement.
-/

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 2600000

/-- The expected public selector, fixed independently of the wallet output. -/
structure PublicAccountPolicy (L : Nat) where
  index : Fin L
  expected : BLSScalar

/-- Select the expected disclosure from the challenged registry enrollment. -/
def PublicAccountPolicy.forEnrollment {Id : Type} {L width limbs : Nat}
    (registry : PresentationEnrollmentRegistry Id L width limbs) (target : Id) : PublicAccountPolicy L :=
  ⟨registry.selectorIndex, registry.selector target⟩

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

local notation "WireObs" => InnerDigestNative.Observation DecoratedWire limbs base.transfer.reps
local notation "WireVerifier" =>
  PreNonceVerifier BlsG1 TomPoint DecoratedWire limbs coreCount L base.transfer family.issuerModel base.pedersen
local notation "PaddedWire" => DecoratedWire × (Fin 2 → Nat)

variable (policy : PublicAccountPolicy L) (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)

/-- Check only the credential recovered from the original wire, with its
verifier-mapped disclosure values. Both failure and the total fallback reject. -/
def selectedWireAccountGuard (raw : DecoratedWire) : Bool :=
  match family.readDecoratedRaw positions n (supplyEnvelope envelope raw) with
  | some (.inr selected) => accountDisclosureMatches policy.index policy.expected selected.2.output
  | _ => false

/-- Add the account policy without changing any proof address or decoded field. -/
noncomputable def accountDecoratedWireVerifier : WireVerifier :=
  let original := family.decoratedWireVerifier envelope positions n
  { original with ok := fun o => original.ok o && family.selectedWireAccountGuard policy envelope positions n o }

noncomputable def accountDecoratedWireParsed :
    ParsedBindingTail base.pedersen (family.accountDecoratedWireVerifier policy envelope positions n) where
  tail := (family.decoratedWireParsed envelope positions n).tail
  sameBytes := (family.decoratedWireParsed envelope positions n).sameBytes

/-- Carry the exact same selected verifier into the four-slot scorer. -/
noncomputable def accountPaddedWireVerifier (pad : Fin 2 → ByteArray) :=
  family.padDecoratedWire pad (family.accountDecoratedWireVerifier policy envelope positions n)

noncomputable def accountPaddedWireParsed (pad : Fin 2 → ByteArray) :
    ParsedBindingTail base.pedersen (family.accountPaddedWireVerifier policy envelope positions n pad) :=
  family.padDecoratedWireParsed pad (family.accountDecoratedWireParsed policy envelope positions n)

private theorem decoratedWire_disclosed_of_read (raw : DecoratedWire)
    (selected : (r : DecoratedRawPresentation) ×
      DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions r)
    (hread : family.readDecoratedRaw positions n (supplyEnvelope envelope raw) = some (.inr selected)) :
    let v := family.decoratedWireVerifier envelope positions n
    v.core.disclosed ((v.scalar 0).statement raw) = bbsSocketDisclosures L selected.2.output.bbs.statement := by
  let r := (family.registration.atNonce (family.nonce n)).native
  let v := family.decoratedDecodedVerifier positions n
  change v.core.disclosed ((v.scalar 0).statement
    ((family.readDecoratedRaw positions n (supplyEnvelope envelope raw)).getD (.inl (family.fallback n)))) = _
  rw [hread]
  change bbsSocketDisclosures L ((BbsPortStatement.ofNative L coreCount selected.2.output.bbs.statement).native
    r.bbsPortRequest) = _
  exact congrArg (bbsSocketDisclosures L) (readBbsVerifierInput_fitsPort selected.2.output.bbsRead).2

/-- The executable account check has precisely the published scalar semantics
of the selected credential in the same BBS statement. -/
theorem selectedWireAccountGuard_iff_of_read (raw : DecoratedWire)
    (selected : (r : DecoratedRawPresentation) ×
      DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions r)
    (hread : family.readDecoratedRaw positions n (supplyEnvelope envelope raw) = some (.inr selected)) :
    let v := family.accountDecoratedWireVerifier policy envelope positions n
    family.selectedWireAccountGuard policy envelope positions n raw = true ↔
      (policy.index, policy.expected) ∈ v.core.disclosed ((v.scalar 0).statement raw) := by
  change _ ↔ (policy.index, policy.expected) ∈ (family.decoratedWireVerifier envelope positions n).core.disclosed
    (((family.decoratedWireVerifier envelope positions n).scalar 0).statement raw)
  rw [family.decoratedWire_disclosed_of_read envelope positions n raw selected hread]
  unfold selectedWireAccountGuard
  rw [hread]
  exact accountDisclosureMatches_iff policy.index policy.expected selected.2.output

/-- Every accepting output of the augmented verifier enforces the account
selector in the exact signed statement used by core extraction. -/
theorem accountDecoratedWireCheckedSelector (raw : DecoratedWire) :
    let v := family.accountDecoratedWireVerifier policy envelope positions n
    v.ok raw = true → (policy.index, policy.expected) ∈ v.core.disclosed ((v.scalar 0).statement raw) := by
  intro v accepted
  have checked := (Bool.and_eq_true_iff.mp accepted).2
  cases hread : family.readDecoratedRaw positions n (supplyEnvelope envelope raw) with
  | none => simp [selectedWireAccountGuard, hread] at checked
  | some decoded =>
    cases decoded with
    | inl fallback => simp [selectedWireAccountGuard, hread] at checked
    | inr selected =>
      exact (family.selectedWireAccountGuard_iff_of_read policy envelope positions n raw selected hread).mp checked

/-- Padding the two auxiliary slots preserves the checked original disclosure. -/
theorem accountPaddedWireCheckedSelector (pad : Fin 2 → ByteArray) (raw : PaddedWire) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    v.ok raw = true → (policy.index, policy.expected) ∈ v.core.disclosed ((v.scalar 0).statement raw) :=
  family.accountDecoratedWireCheckedSelector policy envelope positions n raw.1

theorem accountPaddedWireGenerators (pad : Fin 2 → ByteArray) :
    (family.accountPaddedWireVerifier policy envelope positions n pad).core.sg = base.generators :=
  family.decoratedGenerators positions n

theorem accountPaddedWireDomOK (pad : Fin 2 → ByteArray) (raw : PaddedWire) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    v.core.domain ((v.scalar 0).statement raw) = family.issuerModel.dom (v.core.pk ((v.scalar 0).statement raw)) :=
  family.decoratedWireDomOK envelope positions n raw.1

theorem accountPaddedWireCoreDecoded (pad : Fin 2 → ByteArray) (raw : PaddedWire) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    v.core.commitments ((v.scalar 0).statement raw) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement raw)).coreCommitments :=
  family.decoratedWireCoreDecoded envelope positions n raw.1

/-- The accepted wire's EV-3 positions read the base schema's signed limb indexes. -/
theorem accountPaddedWirePositions (pad : Fin 2 → ByteArray) (raw : PaddedWire) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    ∃ len : (v.core.committedIndexes ((v.scalar 0).statement raw)).length = coreCount,
      ∀ j, (v.core.committedIndexes ((v.scalar 0).statement raw))[(v.codec.request.corePosition j).val]'
        (by simpa only [len] using (v.codec.request.corePosition j).isLt) = base.layout.layout.limbsSignedIndex j :=
  family.decoratedWirePositions envelope positions n raw.1

theorem accountPaddedWireFramed (pad : Fin 2 → ByteArray) (raw : PaddedWire) :
    ∃ s m hn, innerMessage base.pedersen (family.accountPaddedWireVerifier policy envelope positions n pad) raw =
      deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size :=
  family.decoratedWireFramed envelope positions n raw.1

/-- The guarded original selected read uses no new public-oracle address. -/
noncomputable def accountDecoratedWireRead (valid : base.transfer.Valid) (width : Nat)
    (pk : family.issuerModel.PK) (raw : DecoratedWire) : OracleComp VerifierReads (Option ByteArray) :=
  if family.selectedWireAccountGuard policy envelope positions n raw then
    family.concreteDecoratedWireRead (profile := profile) envelope positions valid width pk n raw
  else pure none

/-- On the fixed public tables, the account check either rejects or returns the
ordinary selected reader's exact target. -/
theorem accountDecoratedWireRead_eval (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire) :
    evalVerifierReads table sh (family.accountDecoratedWireRead (profile := profile)
      policy envelope positions n valid width pk raw) =
      if family.selectedWireAccountGuard policy envelope positions n raw then
        evalVerifierReads table sh (family.concreteDecoratedWireRead (profile := profile) envelope positions
          valid width pk n raw)
      else none := by
  unfold accountDecoratedWireRead
  split <;> rfl

/-- The guarded read accepts the same message as the underlying read, and only
when the same raw credential passes the public account check. -/
theorem accountDecoratedWireRead_eq_some_iff (valid : base.transfer.Valid) (width : Nat) (pk : family.issuerModel.PK)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire) (message : ByteArray) :
    evalVerifierReads table sh (family.accountDecoratedWireRead (profile := profile)
      policy envelope positions n valid width pk raw) = some message ↔
      family.selectedWireAccountGuard policy envelope positions n raw = true ∧
      evalVerifierReads table sh (family.concreteDecoratedWireRead (profile := profile) envelope positions
        valid width pk n raw) = some message := by
  rw [family.accountDecoratedWireRead_eval (profile := profile)]
  cases family.selectedWireAccountGuard policy envelope positions n raw <;> simp only [Bool.false_eq_true,
    ite_false, ite_true, reduceCtorEq, false_and, true_and, eq_self]

/-- Source acceptance and freshness imply the actual account-guarded selected
score on the same original output, public tables and physical signing log. -/
theorem accountDecoratedWireRead_sound (valid : base.transfer.Valid) (width : Nat) (k : K)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire)
    (log : SigningLog) (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.accountDecoratedWireRead (profile := profile)
      policy envelope positions n valid width (family.issuerModel.pk k) raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.accountDecoratedWireVerifier policy envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen v table sh
      (family.accountDecoratedWireParsed policy envelope positions n) raw
    family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n) (family.issuerModel.pk k) obs log = true := by
  obtain ⟨guard, selected⟩ := (family.accountDecoratedWireRead_eq_some_iff (profile := profile)
    policy envelope positions n valid width (family.issuerModel.pk k) table sh raw message).mp accepted
  let v := family.decoratedWireVerifier envelope positions n
  let parsed := family.decoratedWireParsed envelope positions n
  let obs := fixedObservation (profile := profile) base.pedersen v table sh parsed raw
  have score : family.decoratedWireChecks (profile := profile) v valid width (family.nonceBytes n)
      (family.issuerModel.pk k) obs log = true :=
    family.concreteDecoratedWireRead_sound (profile := profile) envelope positions valid width k n table sh raw log
      message selected fresh
  change family.decoratedWireChecks (profile := profile) (family.accountDecoratedWireVerifier policy envelope positions n)
    valid width (family.nonceBytes n) (family.issuerModel.pk k) obs log = true
  simp only [decoratedWireChecks, Bool.and_eq_true, decide_eq_true_eq] at score ⊢
  exact ⟨⟨Bool.and_eq_true_iff.mpr ⟨score.1.1, guard⟩, score.1.2⟩, score.2⟩

/-- With the two real padding replies, the successful read is counted by the
registered score of the same four-slot account-guarded verifier. -/
theorem accountDecoratedWireRead_padded_sound (pad : Fin 2 → ByteArray)
    (valid : base.transfer.Valid) (width : Nat) (k : K)
    (table : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (raw : DecoratedWire)
    (log : SigningLog) (message : ByteArray)
    (accepted : evalVerifierReads table sh (family.accountDecoratedWireRead (profile := profile)
      policy envelope positions n valid width (family.issuerModel.pk k) raw) = some message)
    (fresh : Signing.MessageFresh log message) :
    let v := family.accountPaddedWireVerifier policy envelope positions n pad
    let obs := fixedObservation (profile := profile) base.pedersen v table sh
      (family.accountPaddedWireParsed policy envelope positions n pad) (raw, padAnswer table pad)
    registeredScore (profile := profile) base.pedersen v tomGT tomHT valid k width (family.nonceBytes n) (obs, log) = true := by
  exact (family.decoratedFixedScore (profile := profile) (family.accountDecoratedWireVerifier policy envelope positions n)
    (family.accountDecoratedWireParsed policy envelope positions n) pad valid width (family.nonceBytes n) k
    table sh raw log).trans
      (family.accountDecoratedWireRead_sound (profile := profile) policy envelope positions n valid width
        k table sh raw log message accepted fresh)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily
