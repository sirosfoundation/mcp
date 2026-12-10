-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentAccountability

/-! # The failure event for anonymous enrollment recovery

Score only the returned witness. On an honest-fresh explanation, a replay
reply can disqualify that signature only in the attributed key's own log.
The statement below is pointwise. A probability theorem must still obtain
the witness and the replay suffixes from the same physical experiment.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest controlled L width limbs : Nat} {G1 PK Nonce : Type}
variable [AddCommGroup G1] [Module BLSScalar G1] {schema : Schema L width limbs}

/-- Duplicate registration and verifier rejection are outside this event.
An acceptance with no valid returned explanation is always charged. -/
def AccountabilityFailure (pg : PedGens G1)
    (original : Original schema PK Nonce G1 honest controlled)
    (result : Option (Recovery L limbs)) : Prop :=
  RecoveryMiss pg original result ∨
    ∃ witness, result = some witness ∧ RecoveredHonestFresh pg original witness

/-- For the attributed honest owner, original-message freshness and the
exact nonce-point equation put the returned signature in one of two cases. It is
novel up to sign even in the full log, or a replay reply at that owner
reconstructs the fixed original point up to reflection. -/
theorem Explains.fullFresh_or_replayPoint (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {who : Fin honest}
    (explains : Explains pg original accepted witness entry) (owner : entry.owner = .inl who)
    (fresh : Signing.MessageFresh (original.originalLogs who) accepted.view.target.message)
    (replayOnly : Logs honest) :
    FullSignatureFresh original replayOnly who accepted witness.signature ∨
      ReplayPointSeen original replayOnly who accepted := by
  classical
  by_cases full : FullSignatureFresh original replayOnly who accepted witness.signature
  · exact Or.inl full
  right
  have fits := explains.signature
  rw [entry.publicKey_matches, owner] at fits
  have seen := Signing.pointSeen_of_late_repeat p256Generator
    (original.registry.publicKey (.inl who)).val
    (fun _ => InnerDigestSigning.p256Representative accepted.digest)
    accepted.view.target ((LogViews.mk original.originalLogs replayOnly).full who)
    witness.signature fits.1 full
  obtain ⟨entry', mem, atPoint⟩ := seen
  rcases List.mem_append.mp mem with prior | later
  · exact (fresh ⟨entry', prior, atPoint.1⟩).elim
  · exact ⟨entry', later, atPoint⟩

/-- Same run, same witness and same successful issuer record in both
honest-owner alternatives. A controlled-owner explanation by itself is
legitimate. The miss case also covers a returned invalid witness. -/
theorem accountabilityFailure_cases (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled} {result : Option (Recovery L limbs)}
    (bad : AccountabilityFailure pg original result) (replayOnly : Logs honest) :
    RecoveryMiss pg original result ∨
      ∃ witness accepted entry who, result = some witness ∧
        Explains pg original accepted witness entry ∧ entry.owner = .inl who ∧
        Signing.MessageFresh (original.originalLogs who) accepted.view.target.message ∧
        (FullSignatureFresh original replayOnly who accepted witness.signature ∨
          ReplayPointSeen original replayOnly who accepted) := by
  rcases bad with miss | ⟨witness, returned, accepted, entry, who, explains, owner, fresh⟩
  · exact Or.inl miss
  · exact Or.inr ⟨witness, accepted, entry, who, returned, explains, owner, fresh,
      explains.fullFresh_or_replayPoint pg owner fresh replayOnly⟩

end DeviceBinding.AnonymousEnrollment
