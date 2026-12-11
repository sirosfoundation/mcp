-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedMatched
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

def oldestOriginal (schema : Schema L width limbs) (p : Profile)
    (pre : PublicPrefix schema I.PK BlsG1 State honest controlled) (nonce : ByteArray) (original : Row) :
    Original schema I.PK ByteArray BlsG1 honest controlled :=
  ⟨pre.registry,pre.issued,pre.issuerKey,pre.domain,p,nonce,original.1.original.wire,
    original.1.original.accepted,byDevice original.2⟩

theorem pickedOriginal_evidence (schema : Schema L width limbs)
    (pre : PublicPrefix schema I.PK BlsG1 State honest controlled)
    (rows : List Row) (z : PickedRows Row p limbs S T U V) (oldest : rows.getLast? = some z.original) :
    registeredEvidence base I schema p pre nonce reads rows =
      some ⟨oldestOriginal base I schema p pre nonce z.original,reads,rows⟩ := by
  simp [registeredEvidence,oldest,oldestOriginal]

variable {schema : Schema L base.transfer.bx limbs}

/-- The recovery candidate is computed solely from the public first-passing
rows, the registered issuance list, and the original's physical log. -/
noncomputable def selectedRecovery (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (z : PickedRows Row p limbs S T U V) : Option (Issuance orig.registry schema × Recovery L limbs) := do
  let a ← z.original.1.parsed
  let b ← z.shake.bind fun leg => leg.2.1.parsed
  let bbs ← z.bbs.bind fun leg => leg.2.1.parsed
  matchedRecovery (profile := p) base.pedersen v valid orig a b (some ((v.scalar 0).proof bbs.output))

theorem selectedRecovery_read (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled) (z : PickedRows Row p limbs S T U V)
    (a b bbs : Obs) (ha : z.original.1.parsed = some a)
    (hb : (z.shake.bind fun leg => leg.2.1.parsed) = some b)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs) :
    selectedRecovery base I v p valid orig z =
      matchedRecovery (profile := p) base.pedersen v valid orig a b (some ((v.scalar 0).proof bbs.output)) := by
  simp only [selectedRecovery,ha,hb,hbb,Option.bind_some,bind]

/-- On the physical returned rows, either the core explanation identifies
an issued original row and witness, or the verifier returns a named
issuer, generator, opening, or selected physical SHA collision witness. -/
def PickedIssuance (orig : Original schema I.PK ByteArray BlsG1 honest controlled) (accepted : RetainedAcceptance BlsG1 L limbs)
    (k : I.K) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (ext table : ByteArray → BindingDigest) (GT HT : TomPoint) (valid : base.transfer.Valid) : Prop :=
  ∃ (b bbs : Obs), (z.shake.bind fun leg => leg.2.1.parsed) = some b ∧ (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs ∧
    let views := pickedViews base p a b z
    let proof := (v.scalar 0).proof bbs.output
    (∃ row witness, matchedRecovery (profile := p) base.pedersen v valid orig a b (some proof) = some (row,witness) ∧
       Explains base.pedersen orig accepted witness row) ∨
    (∃ ops m A e, bbsExtract base.pedersen v a proof = .sig ops m A e ∧
      UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) ∨
    IssuerKeyExposure base.pedersen v k a proof ∨ GeneratorRelationAt base.pedersen v a proof ∨
    MatchedOpeningRelation base.pedersen v orig ext GT HT valid views proof ∨
    selectedCollision base.pedersen v (scheduledRound p) table parsed views ∨
    collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a)

theorem pickedIssuance_of_checks (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (z : PickedRows Row p limbs S T U V) (a : Obs) (ext table : ByteArray → BindingDigest)
    (GT HT : TomPoint) (valid : base.transfer.Valid)
    (src : MatchedOriginal base.pedersen v orig accepted a)
    (key : v.core.pk ((v.scalar 0).statement a.output) = I.pk k)
    (checked : PickedMatched base I v parsed p z a ext table GT HT valid) :
    PickedIssuance base I v parsed p orig accepted k z a ext table GT HT valid := by
  obtain ⟨b,bbs,bs,bb,digest,conclusion⟩ := checked
  refine ⟨b,bbs,bs,bb,?_⟩
  let views := pickedViews base p a b z
  let proof := (v.scalar 0).proof bbs.output
  rcases conclusion with ⟨device,pair⟩ | collision | collision
  · have cases := matchedRecovery_or_break base.pedersen v ext GT HT valid k orig accepted views proof src key pair device digest
    rcases cases with explanation | unissued | keyLeak | gen | opening
    · exact Or.inl explanation
    · exact Or.inr (Or.inl unissued)
    · exact Or.inr (Or.inr (Or.inl keyLeak))
    · exact Or.inr (Or.inr (Or.inr (Or.inl gen)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl opening))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl collision)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr collision)))))

end DeviceBinding.AnonymousEnrollment.Search
