-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedChecks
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

/-- Both transcripts for extraction and every optional auxiliary view
depend only on the returned physical rows. The original, SHAKE and BBS
legs must actually parse; each named collision is evaluated on actual
observed preimages. -/
def PickedMatched (z : PickedRows Row p limbs S T U V) (a : Obs)
    (ext table : ByteArray → BindingDigest) (GT HT : TomPoint) (valid : base.transfer.Valid) : Prop :=
  ∃ (b bbs : Obs), (z.shake.bind fun leg => leg.2.1.parsed) = some b ∧
    (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs ∧
    ext (innerMessage base.pedersen v a.output) = a.inner ∧
    let views := pickedViews base p a b z
    ((MatchedSiblingChecks base.pedersen v ext GT HT valid views ∧
       BbsPairAt base.pedersen v a ((v.scalar 0).proof bbs.output)) ∨
     selectedCollision base.pedersen v (scheduledRound p) table parsed views ∨
     collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a))

include indexFits in
/-- Fully physical first-passing certificate on a successful joint search.
The oldest snapshot and its per-device signing log are retained. The SHAKE
and BBS rows are the selected returned wires. The transfer and field views
are likewise taken from the native selected rows. -/
theorem supportedPickedMatched (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (message : ∀ out : MultiUser.SelectedOutput base, innerMessage base.pedersen v out =
       (signingTarget (bbsEphDevicePort {base with nonce := out.1}) out.2).message)
    (valid : base.transfer.Valid) (GT HT : TomPoint) :
    let fit := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let admit := nativeSearchCheck base I v p check GT HT valid
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (tables y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) →
    ∀ (x : PartnerCoins limbs base.transfer.reps T U V) (c : Center) (a : Obs),
      let report := fun j => family (x,j)
      let table := fillSHA cache (originalPartnerTable cache outside x)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []
      rowCenter base (report (.inl ())) = some c → (report (.inl ())).1.parsed = some a → admit a = true →
      (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) →
      (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
        cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) →
      cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
      (∀ z, pickRegistered base p fit admit S T U V rows = some z → z.shake ≠ none → ¬z.auxMiss →
        z.original = report (.inl ()) ∧ rows.getLast? = some z.original ∧
        PickedMatched base I v parsed p z a (fillSHA cache outside) table GT HT valid) ∨
      scheduledFieldCollision base p table c a report := by
  intro fit admit cache tables P hf
  obtain ⟨tape,readback⟩ := supportedPickedEvidence base I v parsed req source p pk nonce shake reads fit indexFits outside admit words tab client family hf
  have wires := familyWires base I v parsed req source p pk nonce shake reads outside words tab client family hf
  intro x c a report table rows accepted actual ok freshT freshF freshB
  rcases readback x c a accepted actual freshT freshF freshB with ⟨chosen,hchosen,old,evidence,_⟩ | collision
  · left
    intro z hselected someShake allAux
    have same := Option.some.inj (hchosen.symm.trans hselected)
    rw [same] at old evidence
    have passes := pickedPhysicalPasses base p fit admit report c a accepted actual z hselected
    refine ⟨old,passes.2.1,?_⟩
    obtain ⟨⟨si,srow⟩,sFound⟩ := Option.ne_none_iff_exists'.mp someShake
    obtain ⟨⟨bi,brow⟩,bFound⟩ := Option.ne_none_iff_exists'.mp (fun h => allAux (Or.inr h))
    obtain ⟨srowEq,sHit⟩ := passes.2.2.1 _ _ sFound
    obtain ⟨browEq,bHit⟩ := passes.2.2.2 _ _ bFound
    let sj := (.inr (.inl (c.binding,si)) : Ix)
    let bj := (.inr (.inr (.inr (.inr (c.bbsSeed,bi)))) : Ix)
    have oldWire := wires x (.inl ())
    have newWire := wires x sj
    have bbsWire := wires x bj
    dsimp only at oldWire newWire bbsWire
    have oldH : tables (x,.inl ()) = table := partnerSHA_original cache outside x
    have newH : tables (x,sj) = table := partnerSHA_original cache outside x
    rw [show phaseTable cache outside words (x,.inl ()) = table from oldH] at oldWire
    rw [show phaseTable cache outside words (x,sj) = table from newH] at newWire
    have oldRead : (report (.inl ())).1.parsed = evalVerifierReads table shake
        (parsedReadback base req source I v parsed p pk nonce (report (.inl ())).1.original.wire) := oldWire.2.1
    have childRead : srow.1.parsed = evalVerifierReads table (Function.update shake (ShakeProjection.address c.binding) (words si))
        (parsedReadback base req source I v parsed p pk nonce srow.1.original.wire) := by
      rw [srowEq]
      exact newWire.2.1
    obtain ⟨b,bp,bOK,origRoot,bRoot,diff⟩ := selectedShakeFacts base I v parsed req source p pk nonce shake fit admit c a table (words si)
      (report (.inl ())) srow actual accepted oldWire.2.2 oldRead childRead sHit
    have bseed : brow.1.forkCenter = brow.1.parsed.map fun b => ⟨b.binding,tables (x,bj) (bbsB0Address base.pedersen v b)⟩ := by
      rw [browEq]
      exact bbsWire.2.2
    have bbsOK := fun o (h : admit o = true) => (nativeSearchCheck_checks base I v p check GT HT valid o h).2.1
    obtain ⟨bbs,bbp,pair⟩ := selectedBbsFacts base I v indexFits outside admit c a x bi cache words (report (.inl ())) brow bbsOK ok
      actual accepted freshB oldWire.2.2 bseed bHit
    refine ⟨b,bbs,by rw [sFound]; exact bp,by rw [bFound]; exact bbp,?_,?_⟩
    · have origFixed := readAt_fixed base I v parsed req source p pk nonce table shake _ a (oldRead.symm.trans actual)
      have digest : a.inner = table (innerMessage base.pedersen v a.output) := congrArg InnerDigestNative.Observation.inner origFixed
      obtain ⟨t,n,hn,shape,ns,hs⟩ := nativeSearchCheck_framed base I v p check GT HT valid message a ok
      rw [digest,shape]
      exact (effectiveDeviceFrame base indexFits outside x.1 x.2.1 cache t n hn ns hs).symm
    · dsimp only
      rcases pair with bbsChecks | bbsCollision
      · let history := historyPartnersAt base I v parsed req source p pk nonce shake (simulateQ (nativeAt shake) client) tape (tableReplies tab)
          reads (scheduledRound p) fit outside admit x.1 x.2.1 x.2.2.1 x.2.2.2
        have measured : pickedPartners base p x z = history := evidence
        have center : history.center = some a := (congrArg Partners.center measured).symm.trans (by change z.original.1.parsed = _; rw [old]; exact actual)
        have device : ¬history.deviceMiss := by
          intro h
          apply allAux
          left
          have hit : (pickedPartners base p x z).deviceMiss := by rw [measured]; exact h
          simpa only [pickedPartners,Partners.deviceMiss,Option.map_eq_none_iff] using hit
        have fromPhysical := physicalMatched base I v parsed req source p pk nonce shake
          (simulateQ (nativeAt shake) client) tape (tableReplies tab) reads indexFits outside check x.1 x.2.1 x.2.2.1 x.2.2.2
          message valid GT HT a b _ _ c.binding (words si) center ok device (by rw [origRoot]; exact freshT) (by rw [origRoot]; exact freshF)
          (oldRead.symm.trans actual) (childRead.symm.trans bp) origRoot bRoot diff (nativeSearchCheck_checks base I v p check GT HT valid b bOK).2.2.1
        have sameViews : partnerViews a b history = pickedViews base p a b z := by
          rw [← measured]
          exact pickedPartnerViews base p x a b z
        change MatchedSiblingChecks base.pedersen v (fillSHA cache outside) GT HT valid (partnerViews a b history) ∨
          selectedCollision base.pedersen v (scheduledRound p) table parsed (partnerViews a b history) at fromPhysical
        rw [sameViews] at fromPhysical
        exact fromPhysical.elim (fun h => Or.inl ⟨h,bbsChecks⟩) (fun h => Or.inr (Or.inl h))
      · exact Or.inr (Or.inr bbsCollision)
  · exact Or.inr collision

end DeviceBinding.AnonymousEnrollment.Search
