-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedRows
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

theorem readAt_fixed (sha : ByteArray → BindingDigest) (sh : ByteArray → Prefix128) (wire : ByteArray) (a : Obs)
    (read : evalVerifierReads sha sh (parsedReadback base req source I v parsed p pk nonce wire) = some a) :
    a = fixedObservation (profile := p) base.pedersen v sha sh parsed a.output := by
  apply registeredRaw_exact base I v parsed req source p pk nonce sha sh (pure wire) a
  rw [registeredRaw_read]
  exact read

/-- Two selected native wires have their actual changed word, common root,
and passing local checks. This includes the precise SHAKE site read by
the updated verifier, even if an earlier trial proposed the same word. -/
theorem selectedShakeFacts (c : Center) (a : Obs) (sha : ByteArray → BindingDigest) (word : Prefix128) (old child : Row)
    (orig : old.1.parsed = some a) (center : rowCenter base old = some c)
    (seed : old.1.forkCenter = old.1.parsed.map fun b => ⟨b.binding,sha (bbsB0Address base.pedersen v b)⟩)
    (left : old.1.parsed = evalVerifierReads sha shake (parsedReadback base req source I v parsed p pk nonce old.1.original.wire))
    (right : child.1.parsed = evalVerifierReads sha (Function.update shake (ShakeProjection.address c.binding) word)
      (parsedReadback base req source I v parsed p pk nonce child.1.original.wire))
    (hit : shakeMatch base p fits check a child.1.parsed = true) :
    ∃ b, child.1.parsed = some b ∧ check b = true ∧ a.binding = c.binding ∧ b.binding = c.binding ∧
      word ≠ shake (ShakeProjection.address c.binding) := by
  have oldSeed := rowCenter_seed base old c center
  rw [oldSeed,orig] at seed
  have root := (congrArg Center.binding (Option.some.inj seed)).symm
  have originalFixed := readAt_fixed base I v parsed req source p pk nonce sha shake _ a (left.symm.trans orig)
  have matched := shakeMatch_eq base I v parsed p shake fits check sha a child.1.parsed c.binding word root originalFixed
    (fun b found => readAt_fixed base I v parsed req source p pk nonce sha _ _ b (right.symm.trans found))
  rw [matched,Bool.and_eq_true,Bool.and_eq_true] at hit
  cases h : child.1.parsed with
  | none => rw [h] at hit; cases hit.1.2
  | some b =>
    refine ⟨b,rfl,?_,root,?_,of_decide_eq_true hit.1.1⟩
    · simpa only [h,Option.any_some] using hit.1.2
    · exact of_decide_eq_true (by simpa only [h,parsedRoot,Option.map_some,Option.getD_some] using hit.2)

include indexFits in
/-- The selected native BBS sibling either satisfies the transcript pair
at the original statement or gives a concrete B0 collision in the physical
base SHA. Its statement/scalar and seed are those parsed from the row. -/
theorem selectedBbsFacts (c : Center) (a : Obs) (x : PartnerCoins limbs base.transfer.reps T U V) (i : Fin V)
    (cache : SharedShaXmd.Cache) (words : Fin S → Prefix128) (old child : Row)
    (localCheck : ∀ o, check o = true → localBbsOK base.pedersen v o = true)
    (accepted : check a = true) (orig : old.1.parsed = some a) (center : rowCenter base old = some c)
    (fresh : cache (blockKey c.bbsSeed.val 1 bbsTag) = none) :
    let tables := phaseTable cache outside words
    let table := fillSHA cache (originalPartnerTable cache outside x)
    let idx := (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : Ix)
    old.1.forkCenter = old.1.parsed.map (fun b => ⟨b.binding,table (bbsB0Address base.pedersen v b)⟩) →
    child.1.forkCenter = child.1.parsed.map (fun b => ⟨b.binding,tables (x,idx) (bbsB0Address base.pedersen v b)⟩) →
    bbsMatch base check c a child.1.parsed child.1.forkCenter = true →
    ∃ b, child.1.parsed = some b ∧
      (BbsPairAt base.pedersen v a ((v.scalar 0).proof b.output) ∨
        collideAt table (bbsB0Address base.pedersen v b) (bbsB0Address base.pedersen v a)) := by
  intro tables table idx oldSeed childSeed hit
  let ext := fillSHA cache outside
  let rb := sha ext x.2.1
  let hash := fun b : Obs => rb (bbsB0Address base.pedersen v b)
  rw [rowCenter_seed base old c center,orig] at oldSeed
  have seed : c.bbsSeed = hash a :=
    (congrArg Center.bbsSeed (Option.some.inj oldSeed)).trans (effectiveBbsSeed base indexFits outside x.1 x.2.1 cache _)
  cases h : child.1.parsed with
  | none => simp [bbsMatch,h] at hit
  | some b =>
    refine ⟨b,rfl,?_⟩
    apply bbsMatch_pair_or_collision base I v indexFits outside check x.1 x.2.1 cache c a b localCheck accepted seed
    rw [h,Option.map_some] at childSeed
    have read : tables (x,idx) (bbsB0Address base.pedersen v b) = hash b :=
      (congrFun (partnerSHA_bbs indexFits cache outside x c.bbsSeed i fresh) (bbsB0Address base.pedersen v b)).trans
        (effectiveBbsSeed base indexFits outside _ x.2.1 cache _)
    rw [h,childSeed,read] at hit
    exact hit

end DeviceBinding.AnonymousEnrollment.Search
