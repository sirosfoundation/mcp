-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousBaseByteForgery
import DeviceBinding.AnonymousEnrollmentReplay

namespace DeviceBinding.AnonymousEnrollment
open Socket

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest controlled L width limbs : Nat} {G1 PK Nonce : Type}

/-- A reply to another enrolled key leaves all three tests for the attributed
key unchanged. The original message test uses the wallet's bytes. Native
freshness and replay point tests use that message's trial-zero address.
The other key's replay reply may be logged at any routed address. -/
theorem other_signing_preserves_attributed_log_tests
    (original nativeOriginal nativeReplay : Logs honest) {who other : Fin honest}
    (different : who ≠ other) (accepted : RetainedAcceptance G1 L limbs) (key : P256Point)
    (signature : Signing.Signature P256Scalar) (otherReplayMessage : ByteArray)
    (otherOriginalReply otherReplayReply : Option (Signing.Signature P256Scalar)) :
    let message := accepted.view.target.message
    let physicalTarget := (MultiUser.baseAcceptance accepted).view.target
    let physicalOriginal' := nativeOriginal.record other physicalTarget.message otherOriginalReply
    let physicalReplay' := nativeReplay.record other otherReplayMessage otherReplayReply
    let hash := fun _ : ByteArray => InnerDigestSigning.p256Representative accepted.digest
    (Signing.MessageFresh ((original.record other message otherOriginalReply) who) message ↔
      Signing.MessageFresh (original who) message) ∧
    (Signing.Fresh ((LogViews.mk physicalOriginal' physicalReplay').full who)
        physicalTarget.message signature ↔
      Signing.Fresh ((LogViews.mk nativeOriginal nativeReplay).full who)
        physicalTarget.message signature) ∧
    (Signing.PointSeen p256Generator key hash physicalTarget (physicalReplay' who) ↔
      Signing.PointSeen p256Generator key hash physicalTarget (nativeReplay who)) := by
  dsimp only
  simp only [LogViews.full, Logs.record_other _ different, iff_self, and_self]

variable [AddCommGroup G1] [Module BLSScalar G1] {schema : Schema L width limbs}

/-- Another explanation of the same returned witness has the same owner.
A valid controlled-owner explanation cannot trigger honest-device freshness. -/
theorem Explains.not_recoveredHonestFresh_of_controlled_owner (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {owner : Fin controlled}
    (explains : Explains pg original accepted witness entry) (controlledOwner : entry.owner = .inr owner) :
    ¬ RecoveredHonestFresh pg original witness := by
  rintro ⟨_, honestEntry, who, honestExplains, honestOwner, _⟩
  have same := entry.owner_eq_of_messages_eq honestEntry
    (explains.fullVector.trans honestExplains.fullVector.symm)
  rw [controlledOwner, honestOwner] at same
  cases same

/-- A valid controlled-owner explanation also rules out an accountability
failure for that returned witness, since it is an actual explanation. -/
theorem Explains.not_accountabilityFailure_of_controlled_owner (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {owner : Fin controlled}
    (explains : Explains pg original accepted witness entry) (controlledOwner : entry.owner = .inr owner) :
    ¬ AccountabilityFailure pg original (some witness) := by
  rintro (miss | honestFresh)
  · exact miss.2 ⟨witness, rfl, accepted, entry, explains⟩
  · obtain ⟨returned, same, returnedFresh⟩ := honestFresh
    cases Option.some.inj same
    exact explains.not_recoveredHonestFresh_of_controlled_owner pg controlledOwner returnedFresh

end DeviceBinding.AnonymousEnrollment
