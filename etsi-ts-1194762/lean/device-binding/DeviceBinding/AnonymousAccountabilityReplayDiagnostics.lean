-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentReplay

/-! # Original and replay signing diagnostics

These pointwise checks keep the accepted message and returned witness fixed.
Original message freshness uses the attributed enrollment's original log.
Strong signature freshness uses that same enrollment's original and replay
logs together.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket

variable {honest controlled L width limbs : Nat} {G1 PK Nonce : Type}
variable [AddCommGroup G1] [Module BLSScalar G1] {schema : Schema L width limbs}

/-- An original successful reply on the exact message excludes the
honest-fresh event for this witness, including explanations using another
issuance row for the same recovered vector. -/
theorem Explains.not_recoveredHonestFresh_of_originalSigned (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {who : Fin honest}
    (explains : Explains pg original accepted witness entry) (owner : entry.owner = .inl who)
    {signature : Signing.Signature P256Scalar}
    (signed : (accepted.view.target.message, signature) ∈ original.originalLogs who) :
    ¬ RecoveredHonestFresh pg original witness := by
  rintro ⟨observed, other, i, explanation, attributed, fresh⟩
  have sameView := Option.some.inj (explains.retained.symm.trans explanation.retained)
  have sameOwner := entry.owner_eq_of_messages_eq other
    (explains.fullVector.trans explanation.fullVector.symm)
  have sameHandle : who = i := Sum.inl.inj (owner.symm.trans (sameOwner.trans attributed))
  rw [← sameHandle, ← sameView] at fresh
  exact fresh ⟨(accepted.view.target.message, signature), signed, rfl⟩

/-- A replay-only reply leaves original freshness intact. The exact returned
signature is fresh in the full log precisely when no replay reply on the
target message matches it up to sign. If such a replay reply exists, the
replay log contains a reply that reconstructs K or its reflection. -/
theorem Explains.replayOnly_signed_diagnostic (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {witness : Recovery L limbs}
    {entry : Issuance original.registry schema} {who : Fin honest}
    (explains : Explains pg original accepted witness entry) (owner : entry.owner = .inl who)
    (fresh : Signing.MessageFresh (original.originalLogs who) accepted.view.target.message)
    (replayOnly : Logs honest) {reply : Signing.Signature P256Scalar}
    (replayed : (accepted.view.target.message, reply) ∈ replayOnly who) :
    RecoveredHonestFresh pg original witness ∧
      ¬ Signing.MessageFresh ((LogViews.mk original.originalLogs replayOnly).full who)
        accepted.view.target.message ∧
      (FullSignatureFresh original replayOnly who accepted witness.signature ↔
        Signing.Fresh (replayOnly who) accepted.view.target.message witness.signature) ∧
      (¬ Signing.Fresh (replayOnly who) accepted.view.target.message witness.signature →
        ReplayPointSeen original replayOnly who accepted) := by
  have fullFreshIff : FullSignatureFresh original replayOnly who accepted witness.signature ↔
      Signing.Fresh (replayOnly who) accepted.view.target.message witness.signature := by
    change Signing.Fresh (original.originalLogs who ++ replayOnly who)
      accepted.view.target.message witness.signature ↔ _
    constructor
    · rintro fullFresh ⟨prior, inReplay, exactMessage, sameSignature⟩
      exact fullFresh ⟨prior, List.mem_append_right _ inReplay, exactMessage, sameSignature⟩
    · rintro replayFresh ⟨prior, inFull, exactMessage, sameSignature⟩
      rcases List.mem_append.mp inFull with inOriginal | inReplay
      · exact fresh ⟨prior, inOriginal, exactMessage⟩
      · exact replayFresh ⟨prior, inReplay, exactMessage, sameSignature⟩
  refine ⟨⟨accepted, entry, who, explains, owner, fresh⟩, ?_, fullFreshIff, ?_⟩
  · intro fullMessageFresh
    exact fullMessageFresh
      ⟨(accepted.view.target.message, reply), List.mem_append_right _ replayed, rfl⟩
  · intro repeated
    rcases explains.fullFresh_or_replayPoint pg owner fresh replayOnly with fullFresh | seen
    · exact (repeated (fullFreshIff.mp fullFresh)).elim
    · exact seen

end DeviceBinding.AnonymousEnrollment
