-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPhysicalChecks
import DeviceBinding.AnonymousSearchMatchedLoss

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

include indexFits in
/-- Any finite role world and recorded prefix agree with their common
exterior on the actual registered device signing frame. -/
theorem effectiveDeviceFrame (c : Cache) (t n hn : ByteArray) (ns : 16 ≤ n.size) (hs : 32 ≤ hn.size) :
    let ext := fillSHA c outside
    fillSHA c (sha (bbsOutside ext s) w) (deviceMessageAddress t n hn) = ext (deviceMessageAddress t n hn) := by
  intro ext
  let addr := deviceMessageAddress t n hn
  have clear : readFirst bbsTag addr = none := by
    cases h : readFirst bbsTag addr with
    | none => rfl
    | some d => exact (deviceMessage_ne_xmdBlock t n hn ns hs d.val 1 bbsTag bbsTag_public
        ((readFirst_spec bbsTag addr d).mp h)).elim
  rw [fillWorld_sha indexFits c ext s w,world_device_message indexFits _ _ t n hn ns hs]
  change bbsOutside (fillSHA c ext) _ addr = ext addr
  simp only [bbsOutside,joinFirst,clear]
  change (c addr).getD ((c addr).getD (outside addr)) = (c addr).getD (outside addr)
  cases c addr <;> rfl

variable (message : ∀ out : MultiUser.SelectedOutput base, innerMessage base.pedersen v out =
  (signingTarget (bbsEphDevicePort {base with nonce := out.1}) out.2).message)

include indexFits message in
/-- Read the native checks, changed SM bit, and shared anchor for the actual
physical SHAKE pair inside the prefix-completed common world. -/
theorem historyPhysical (valid : base.transfer.Valid) (GT HT : TomPoint) (a b : Obs)
    (left right : ByteArray) (k : BindingDigest) (word : Prefix128) :
    let c := fun j => PrefixHashRead.shaAt j reads
    let ext := fillSHA c outside
    let table := fillSHA c (sha (bbsOutside ext s) w)
    let read := MultiUser.parsedReadback base req source I v parsed p pk nonce
    evalVerifierReads table shake (read left) = some a →
    evalVerifierReads table (Function.update shake (ShakeProjection.address k) word) (read right) = some b →
    a.binding = k → b.binding = k → word ≠ shake (ShakeProjection.address k) →
    localDeviceOK base I v p GT HT valid a = true → localDeviceOK base I v p GT HT valid b = true →
    commonDeviceChecks (profile := p) base.pedersen v ext GT HT valid b ∧
      (∃ i, (observationAnswer p valid a).2.smBit i ≠ (observationAnswer p valid b).2.smBit i) ∧
      (sharesAnchor base.pedersen v a.output b.output ∨ anchorCollision base.pedersen v table parsed a b) := by
  intro c ext table read orig child ra rb diff okA okB
  have good := physicalChecks base I v parsed req source p pk nonce shake table valid GT HT left right a b k word orig child ra rb diff okA okB
  refine ⟨?_,good.2.2⟩
  let patched := Function.update shake (ShakeProjection.address k) word
  obtain ⟨env,reg,out,_,dispatch,same⟩ := selectedReadback base I v parsed req source p pk nonce patched table right b child
  obtain ⟨t,hn,shape,ns,hs⟩ := (registeredBbsEph_signingFrame dispatch rfl).2.2
  have fixed : b = fixedObservation (profile := p) base.pedersen v table patched parsed b.output := by rw [same]; rfl
  have inner : b.inner = table (innerMessage base.pedersen v b.output) := congrArg InnerDigestNative.Observation.inner fixed
  have frame : innerMessage base.pedersen v b.output = deviceMessageAddress t (req p pk nonce).nonce hn := by
    rw [message,same]
    exact shape
  apply localDeviceOK_common base I v p ext GT HT valid b okB
  rw [inner,frame]
  exact effectiveDeviceFrame base indexFits outside s w c _ _ _ ns hs

include indexFits message in
/-- The two observed bytes from the physical SHAKE retry and all returned
SHA auxiliary observations suffice for the native matched recovery checks.
The verifier's message-port identity is the one proved by runtimePort_message. -/
theorem physicalMatched (valid : base.transfer.Valid) (GT HT : TomPoint) (a b : Obs)
    (left right : ByteArray) (k : BindingDigest) (word : Prefix128) :
    let fit := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let roles := scheduledRound p
    let c := fun j => PrefixHashRead.shaAt j reads
    let ext := fillSHA c outside
    let table := fillSHA c (sha (bbsOutside ext s) w)
    let read := MultiUser.parsedReadback base req source I v parsed p pk nonce
    let admit := nativeSearchCheck base I v p check GT HT valid
    let z := historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads roles fit outside admit s w xs ys
    let views := partnerViews a b z
    z.center = some a → admit a = true → ¬z.deviceMiss →
    (∀ (j : Fin limbs) (i : Fin base.transfer.reps), c (transferAddress a.binding j i) = none) →
    (∀ i : Option (PARoles p), c (firstAddress table (roleInput (i.map roles) a.binding) (roleDST (i.map roles))) = none) →
    evalVerifierReads table shake (read left) = some a →
    evalVerifierReads table (Function.update shake (ShakeProjection.address k) word) (read right) = some b →
    a.binding = k → b.binding = k → word ≠ shake (ShakeProjection.address k) →
    localDeviceOK base I v p GT HT valid b = true →
    MatchedSiblingChecks base.pedersen v ext GT HT valid views ∨
      selectedCollision base.pedersen v roles table parsed views := by
  intro fit roles c ext table read admit z views center ok found freshT freshF orig child ra rb diff okB
  have native := fun o (h : admit o = true) => (nativeSearchCheck_checks base I v p check GT HT valid o h).2.2.1
  obtain ⟨physical,bit,anchor | coll⟩ := historyPhysical base I v parsed req source p pk nonce shake reads indexFits outside s w message valid
    GT HT a b left right k word orig child ra rb diff (native a ok) okB
  · exact historyMatched base I v parsed req source p pk nonce shake wallet tape reply reads indexFits outside admit s w xs ys valid GT HT
      a b (nativeSearchCheck_framed base I v p check GT HT valid message) native center ok found freshT freshF anchor physical bit
  · exact Or.inr (Or.inl coll)

end DeviceBinding.AnonymousEnrollment.Search
