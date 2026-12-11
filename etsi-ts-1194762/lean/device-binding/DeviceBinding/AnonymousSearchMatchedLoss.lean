-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchMatched

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {R : Type} {L limbs coreCount T U V honest : Nat}

variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (rounds : R → SMRound) (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U) (ys : Fin V → BindingDigest)

/-- Include the selected input tables alongside the proposed words so that
the actual prefix pins and collision addresses remain observable. -/
abbrev PartnerCoins (n m T U V : Nat) :=
  SeedTable × World n m × SearchCoins m T U × (Fin V → BindingDigest)

noncomputable def samplePartnerCoins (n m T U V : Nat) : ProbComp (PartnerCoins n m T U V) := do
  let s ← drawSeeds
  let w ← $ᵗ (World n m)
  let xs ← $ᵗ (SearchCoins m T U)
  let ys ← $ᵗ (Fin V → BindingDigest)
  pure (s,w,xs,ys)

include indexFits in
/-- Uniform in the frozen prefix, outside SHA, signing responses and wallet
tape. A parsed eligible center with fresh selected device sites can lose its
BBS return or fail to form native recovery checks outside the selected
collision event only at the named finite-search rates. -/
theorem historyMatched_miss (valid : base.transfer.Valid) (GT HT : TomPoint)
    (framed : ∀ o : Obs, check o = true →
      ∃ t n hn, innerMessage base.pedersen v o.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size)
    (native : ∀ o, check o = true → localDeviceOK base I v p GT HT valid o = true)
    (qWallet qRead ht hx hb T U V : Nat)
    (hw : IsQueryBoundP wallet (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) :
    let fit := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let roles := scheduledRound p
    let c := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA c outside
    let table := fun (x : PartnerCoins limbs base.transfer.reps T U V) => fillSHA c (sha (bbsOutside ext x.1) x.2.1)
    let records := fun (x : PartnerCoins limbs base.transfer.reps T U V) =>
      historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads roles fit outside check x.1 x.2.1 x.2.2.1 x.2.2.2
    let words := fun o : Obs => (observationAnswer p valid o).2
    Pr{let x ← samplePartnerCoins limbs base.transfer.reps T U V}[
      ∃ a : Obs, (records x).center = some a ∧ check a = true ∧
        ((records x).bbs = none ∨
          ((∀ (j : Fin limbs) (i : Fin base.transfer.reps), c (transferAddress a.binding j i) = none) ∧
           (∀ i : Option (PARoles p), c (firstAddress (table x) (roleInput (i.map roles) a.binding) (roleDST (i.map roles))) = none) ∧
           ∃ b : Obs, sharesAnchor base.pedersen v a.output b.output ∧
             commonDeviceChecks (profile := p) base.pedersen v ext GT HT valid b ∧
             (∃ i, (words a).smBit i ≠ (words b).smBit i) ∧
             ¬(MatchedSiblingChecks base.pedersen v ext GT HT valid (partnerViews a b (records x)) ∨
               selectedCollision base.pedersen v roles (table x) parsed (partnerViews a b (records x)))))] ≤
      deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V := by
  intro fit roles c ext table records words
  let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
  let score := fun z : Option Obs => z.any check
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let coins := samplePartnerCoins limbs base.transfer.reps T U V
  have eq : records <$> coins = commonPartners roles fit ext raw score parsedRoot payload T U V := by
    simp only [coins,samplePartnerCoins,map_bind,map_pure,records,historyPartnersAt,commonPartners,ext,c,score,payload,raw]
  have bound := registeredWithHistory_miss base I v parsed req source p pk nonce shake wallet tape reply reads fit indexFits ext check
    qWallet qRead ht hx hb T U V hw hr
  change Pr{let z ← commonPartners roles fit ext raw score parsedRoot payload T U V}[score z.center = true ∧ z.miss] ≤ _ at bound
  rw [← eq,prEvent_map] at bound
  apply (prEvent_mono coins _ _ ?_).trans bound
  rintro x ⟨a,center,ok,miss⟩
  refine ⟨by change ((records x).center.any check) = true; simpa only [center,Option.any_some] using ok,?_⟩
  rcases miss with bbs | ⟨freshT,freshF,b,anchor,checked,bit,fail⟩
  · exact Or.inr bbs
  · left
    by_contra success
    exact fail (historyMatched base I v parsed req source p pk nonce shake wallet tape reply reads indexFits outside check
      x.1 x.2.1 x.2.2.1 x.2.2.2 valid GT HT a b framed native center ok success freshT freshF anchor checked bit)

end DeviceBinding.AnonymousEnrollment.Search
