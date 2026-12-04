-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DecoratedPreparedSource
import NativeObservedChallengeRows

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket Star CanonicalFourSlot AcceptedTranscript

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {limbs coreCount L : Nat} {profile : Profile}
variable {base : BbsEphRequest limbs coreCount L} {template : AnnexPresentationRequest}
variable {Nonce K PairingTarget : Type}
variable [AddCommGroup PairingTarget] [Module BLSScalar PairingTarget] [DecidableEq PairingTarget]
variable (family : ConfiguredRawFamily base template Nonce K PairingTarget)

theorem decoratedWire_nonce (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw)) :
    (DeviceCanonicalCodecs.Stmt.decoded (family.decoratedWireVerifier envelope positions n).codec
      retained.output.retained.retained.2.statement).nonce = family.nonceBytes n :=
  ((family.decoratedWireVerifier envelope positions n).codec.stmt_matches
    retained.output.retained.retained.2.statement).2.2.2.2

theorem decoratedWire_registration (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (valid : base.transfer.Valid) (bitsMatch : base.layout.deviceAttribute.bits = base.transfer.bx)
    (paramsMatch : base.layout.params = deviceParamsBytes profile base.transfer) :
    DeviceRegistrationMatches base.layout.deviceAttribute.bits limbs
      (family.decoratedWireVerifier envelope positions n).codec.request.params profile base.transfer :=
  (nonceFamily_enrollmentConfig base profile valid bitsMatch paramsMatch).1

theorem decoratedWire_issuer (envelope : DecoratedEnvelope) (positions : DisclosurePositions) (n : Nonce)
    (raw : DecoratedWire) :
    let v := family.decoratedWireVerifier envelope positions n
    v.core.pk ((v.scalar 0).statement raw) = (family.fallback n).configuredPublicKey family.bp2 := rfl

/-- The selected registered reader preserves the original message and tail. -/
theorem decoratedWireLogicalKey (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (n : Nonce) (raw : DecoratedWire)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw))
    (key : LogicalDeviceKey)
    (frame : (family.registration.atNonce (family.nonce n)).native.codec.hashIn
      retained.output.retained.retained.2.statement retained.output.retained.retained.2.wire.first = key) :
    let w := family.decoratedWireVerifier envelope positions n
    let parsed := family.decoratedWireParsed envelope positions n
    (innerMessage base.pedersen w raw, BindingTail.toBytes limbs base.transfer.reps (parsed.tail raw)) = key := by
  intro w parsed
  let v := family.decoratedDecodedVerifier positions n
  let get := (family.readDecoratedRaw positions n (supplyEnvelope envelope raw)).getD (.inl (family.fallback n))
  have read : family.readDecoratedRaw positions n (supplyEnvelope envelope raw) = some (.inr ⟨_, retained⟩) := by
    unfold readDecoratedRaw
    change (readDecoratedBbsEphOutput (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw)).map
      (fun out => (.inr ⟨supplyEnvelope envelope raw, out⟩ : family.DecoratedDecoded positions n)) = _
    rw [retained.accepted]
    rfl
  have found : get = .inr ⟨supplyEnvelope envelope raw, retained⟩ := by
    simp only [get, read, Option.getD_some]
  rw [innerLogicalKey]
  change v.codec.hashIn (v.device.statement get) (v.device.first get) = _
  rw [found]
  exact frame

/-- The selected observer reads the source frame's exact signing message
    and binding tail, and therefore its complete device challenge tuple
    comes from the same public tables. -/
theorem decoratedWireObservation_device (envelope : DecoratedEnvelope) (positions : DisclosurePositions)
    (valid : base.transfer.Valid) (n : Nonce) (raw : DecoratedWire)
    (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (retained : DecoratedBbsEphRead (family.registration.atNonce (family.nonce n)).native positions
      (supplyEnvelope envelope raw))
    (key : LogicalDeviceKey)
    (frame : (family.registration.atNonce (family.nonce n)).native.codec.hashIn
      retained.output.retained.retained.2.statement retained.output.retained.retained.2.wire.first = key) :
    let w := family.decoratedWireVerifier envelope positions n
    let obs := fixedObservation (profile := profile) base.pedersen w table shake
      (family.decoratedWireParsed envelope positions n) raw
    obs.inner = table key.1 ∧ wireDeviceAnswer (profile := profile) valid obs =
      fixedDeviceAnswer table shake profile limbs base.transfer.reps base.transfer.bc
        (valid.challengeMax.trans (by decide)) key := by
  intro w obs
  let parsed := family.decoratedWireParsed envelope positions n
  have logical := family.decoratedWireLogicalKey envelope positions n raw retained key frame
  have target : obs.inner = table key.1 := congrArg (fun value : LogicalDeviceKey => table value.1) logical
  have address := congrArg (fun value : LogicalDeviceKey => bindingAddress (table value.1) value.2) logical
  have root : obs.binding = fixedRoot table key := congrArg table address
  have words : obs.words = fixedVerifierWords table shake profile limbs base.transfer.reps (fixedRoot table key) :=
    congrArg (fixedVerifierWords table shake profile limbs base.transfer.reps) root
  refine ⟨target, ?_⟩
  let project := projectDeviceTuple profile limbs base.transfer.reps base.transfer.bc (valid.challengeMax.trans (by decide))
  change project (obs.binding, obs.words) = project (fixedRoot table key, _)
  exact congrArg project (Prod.ext root words)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily

#print axioms DeviceBinding.SharedShaReplay.AuxiliaryCommon.ConfiguredRawFamily.decoratedWireObservation_device
namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

variable {Bls Tom : Type} {limbs coreCount L : Nat} {profile : Profile}
variable {r : BbsEphRequest limbs coreCount L}

/-- Interpret the source's read-only SHA and SHAKE results at the exact
    frame key, including every selected device challenge row. -/
theorem SourceEphPrepared.publicOrigin_of_tableWords
    (source : SourceEphPrepared Bls Tom limbs r.transfer.reps)
    (valid : r.transfer.Valid) (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (innerSha : source.innerSha = frameUint 32 (sha source.message).val)
    (root : source.root = frameUint 32 (fixedRoot sha (source.message, source.proof.frame.wire.tail)).val)
    (representative : source.representative = unsigned source.innerSha % p256Order)
    (sigR : source.sigR = source.noncePoint.x.val % p256Order)
    (hPoint : kestrelP256NaturalScale (p256CanonicalCoordinates p256Generator)
      ((source.representative * Nat.powMod source.sigR (p256Order - 2) p256Order) % p256Order) = some source.hPoint)
    (smScale : ∀ i, source.smScale i = kestrelP256NaturalScale (some (source.noncePoint.x.val, source.noncePoint.y.val))
      ((source.proof.sm i).alpha.val % p256Order))
    (challenges : source.challenges = SourceEphChallengeRows.ofPublicTables (fun key => sha (bytes key))
      (fun key => shake (bytes key)) profile limbs r.transfer.reps r.transfer.bc
      (fixedRoot sha (source.message, source.proof.frame.wire.tail))) :
    source.PublicOrigin (r := r) (sha source.message)
      (fixedDeviceAnswer sha shake profile limbs r.transfer.reps r.transfer.bc
        (valid.challengeMax.trans (by decide)) (source.message, source.proof.frame.wire.tail)) := by
  refine ⟨innerSha, root, representative, sigR, hPoint, smScale, ?_⟩
  exact challenges.trans (SourceEphChallengeRows.ofObserved_publicByteTables sha shake profile limbs r.transfer.reps
    r.transfer.bc (valid.challengeMax.trans (by decide : 128 ≤ 256)) (fixedRoot sha (source.message, source.proof.frame.wire.tail))).symm

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.SourceEphPrepared.publicOrigin_of_tableWords
