-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedIssuance
import DeviceBinding.AnonymousCheckedAccountability
import DeviceBinding.AnonymousRegisteredExperiment
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

local notation "Row" => LayoutRow base × WalletLog honest

variable {controlled width : Nat} {State : Type}

variable {schema : Schema L base.transfer.bx limbs}

/-- Public native forgery candidate from just the registered original and
its physical SHAKE sibling, tested against the full signing log. -/
noncomputable def selectedForgery (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (full : Logs honest) (z : PickedRows Row p limbs S T U V) := do
  let a ← z.original.1.parsed
  let b ← z.shake.bind fun leg => leg.2.1.parsed
  physicalForgery (profile := p) base.pedersen v valid (fun i => orig.registry.publicKey (.inl i)) accepted a b full

/-- Apply the issuer and device alternatives to a failure of the actual
public recovery algorithm. The suffix is the physical signing log supplied
to the native challenger; the conclusion holds for every such suffix. -/
theorem pickedAccountability (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (z : PickedRows Row p limbs S T U V) (a : Obs) (ext table : ByteArray → BindingDigest)
    (GT HT : TomPoint) (valid : base.transfer.Valid) (suffix : Logs honest)
    (center : z.original.1.parsed = some a)
    (issuance : PickedIssuance base I v parsed p orig accepted k z a ext table GT HT valid)
    (bad : AccountabilityFailure base.pedersen orig ((selectedRecovery base I v p valid orig z).map Prod.snd)) :
    (selectedForgery base I v p valid orig accepted (LogViews.mk orig.originalLogs suffix).full z).isSome ∨
    (∃ i, ReplayPointSeen orig suffix i accepted) ∨
    ∃ (b bbs : Obs), (z.shake.bind fun leg => leg.2.1.parsed) = some b ∧ (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs ∧
      let views := pickedViews base p a b z
      let proof := (v.scalar 0).proof bbs.output
      (∃ ops m A e, bbsExtract base.pedersen v a proof = .sig ops m A e ∧ UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) ∨
      IssuerKeyExposure base.pedersen v k a proof ∨ GeneratorRelationAt base.pedersen v a proof ∨
      MatchedOpeningRelation base.pedersen v orig ext GT HT valid views proof ∨
      selectedCollision base.pedersen v (scheduledRound p) table parsed views ∨
      collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a) := by
  obtain ⟨b,bbs,bs,bb,branches⟩ := issuance
  rcases branches with ⟨row,w,returned,explains⟩ | others
  · rw [selectedRecovery_read base I v p valid orig z a b bbs center bs bb,returned] at bad
    rcases bad with miss | ⟨w',projected,accepted',entry,who,other,owner,fresh⟩
    · exact (miss.2 ⟨w,rfl,accepted,row,explains⟩).elim
    · have eqW : w = w' := Option.some.inj projected
      subst w'
      have eqA : accepted = accepted' := Option.some.inj (explains.retained.symm.trans other.retained)
      subst accepted'
      have sameOwner := (row.owner_eq_of_messages_eq entry (explains.fullVector.trans other.fullVector.symm)).trans owner
      rcases explains.fullFresh_or_replayPoint base.pedersen sameOwner fresh suffix with full | hit
      · left
        unfold selectedForgery
        rw [center,bs]
        exact physicalForgery_of_matched (profile := p) base.pedersen v valid orig accepted a b (some ((v.scalar 0).proof bbs.output))
          suffix row w who sameOwner returned explains full
      · exact Or.inr (Or.inl ⟨who,hit⟩)
  · exact Or.inr (Or.inr ⟨b,bbs,bs,bb,others⟩)

end DeviceBinding.AnonymousEnrollment.Search
