-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredRecoveryGame

namespace DeviceBinding.AnonymousEnrollment.Search
open Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning OracleComp OracleSpec AcceptedTranscript Rewinding
set_option maxHeartbeats 1500000
variable {L limbs N width honest controlled : Nat} {Nonce State G1 PK : Type}

variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)


/-- For an actual checked return, read the signing history of the enrollment
in the returned record. Every explanation of this same recovered vector has
the same owner, including after a renewal that creates another issuer record. -/
theorem explained_originalFresh_iff (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (row : Issuance e.original.registry schema)
    (w : Recovery L limbs) (explained : Explains base.pedersen e.original accepted w row) :
    RecoveredHonestFresh base.pedersen e.original w ↔
      ∃ i : Fin honest, row.owner = .inl i ∧
        Signing.MessageFresh (e.original.originalLogs i) accepted.view.target.message := by
  constructor
  · rintro ⟨observed,other,i,expl,who,fresh⟩
    cases Option.some.inj (explained.retained.symm.trans expl.retained)
    have owner := row.owner_eq_of_messages_eq other (explained.fullVector.trans expl.fullVector.symm)
    exact ⟨i,owner.trans who,fresh⟩
  · rintro ⟨i,who,fresh⟩
    exact ⟨accepted,row,i,explained,who,fresh⟩

/-- On a supported original with the selected BBS pair, the record and signature
actually returned by the registered extractor explain that same original.
The frozen failure event on this return is exactly unsigned-message freshness
for its own honest enrollment. -/
theorem registeredAccountabilityOutput_explains_iff (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat) (check : I.PK → ByteArray → Obs → Bool)
    (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (z : PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V)
    (a b bbs : Obs) (k : I.K) (accepted : RetainedAcceptance BlsG1 L limbs)
    (row : Issuance e.original.registry schema) (w : Recovery L limbs)
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      (check e.original.issuerKey (encode e.original.nonce)) S T U V e.rows = some z)
    (ha : z.original.1.parsed = some a)
    (hb : (z.shake.bind fun leg => leg.2.1.parsed) = some b)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (src : MatchedOriginal base.pedersen v (byteOriginal encode e.original) accepted a)
    (pair : BbsPairAt base.pedersen v a ((v.scalar 0).proof bbs.output))
    (key : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (returned : (registeredAccountabilityOutput base I v schema encode p valid S T U V check e).returned = some (row,w)) :
    Explains base.pedersen e.original accepted w row ∧
      ((registeredAccountabilityOutput base I v schema encode p valid S T U V check e).failure base I ↔
        ∃ i : Fin honest, row.owner = .inl i ∧
          Signing.MessageFresh (e.original.originalLogs i) accepted.view.target.message) := by
  have found := returned
  simp only [registeredAccountabilityOutput,picked] at found
  change selectedRecovery base I v p valid (byteOriginal encode e.original) z = some (row,w) at found
  rw [selectedRecovery_read base I v p valid _ z a b bbs ha hb hbb] at found
  have ex := (byteOriginal_explains base.pedersen encode e.original accepted w row).mp
    (matchedRecovery_explains (profile := p) base.pedersen v valid k src pair key found)
  refine ⟨ex,?_⟩
  unfold ReturnedAccountability.failure
  rw [returned]
  change AccountabilityFailure base.pedersen e.original (some w) ↔ _
  have ok : Explained base.pedersen e.original w := ⟨accepted,row,ex⟩
  simpa [AccountabilityFailure,RecoveryMiss,ok] using
    (explained_originalFresh_iff base I schema e accepted row w ex)

end DeviceBinding.AnonymousEnrollment.Search
