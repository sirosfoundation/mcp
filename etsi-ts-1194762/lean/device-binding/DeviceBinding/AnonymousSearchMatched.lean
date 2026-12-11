-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPinnedPartners
import DeviceBinding.AnonymousMatchedAlternatives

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

/-- The selected device observations are the typed values in the actual first
passing results. A missing result uses the retained center for totality. -/
def partnerViews {O : Type} {n m : Nat} (a b : O) (z : Partners (Option O) R n m) : SelectedViews O n R :=
  ⟨a,b, fun j => ((z.transfer j).bind (·.2)).getD a, fun i => ((z.field i).bind (·.2)).getD a⟩

private theorem typedReturn {K O : Type} (o : O) (hit : Option (K × Option O)) (accept : O → Bool)
    (someHit : hit ≠ none) (scored : ∀ k x, hit = some (k,x) → x.any accept = true) :
    ∃ k, hit = some (k,some ((hit.bind (·.2)).getD o)) ∧ accept ((hit.bind (·.2)).getD o) = true := by
  cases h : hit with
  | none => exact (someHit h).elim
  | some kv =>
    obtain ⟨k,x⟩ := kv
    have ok := scored k x h
    cases x with
    | none => contradiction
    | some x => exact ⟨k,rfl,ok⟩

/-- This predicate runs the native device checks against the inner digest
actually read. It can be conjoined with the BBS and admission checks. -/
noncomputable def localDeviceOK (GT HT : TomPoint) (valid : base.transfer.Valid) (o : Obs) : Bool := by
  classical
  exact decide (nativeDeviceChecks p256_order_annihilates (fun _ => InnerDigestSigning.p256Representative o.inner)
    base.pedersen GT HT (v.codec.nativeStatement (v.device.statement o.output) base.transfer.bx)
    (deviceBody base.pedersen v o.output,(o.binding,observationWords p (valid.challengeMax.trans (by decide)) o)))

theorem scored_localDeviceOK (GT HT : TomPoint) (valid : base.transfer.Valid) (k : I.K)
    (schemaWidth : Nat) (o : Obs) (log : SigningLog)
    (accepted : registeredScore (profile := p) base.pedersen v GT HT valid k schemaWidth nonce (o,log) = true) :
    localDeviceOK base I v p GT HT valid o = true := by
  classical
  exact decide_eq_true (registered_scored_device base.pedersen v GT HT valid k schemaWidth nonce o log accepted)

theorem localDeviceOK_common (GT HT : TomPoint) (valid : base.transfer.Valid) (o : Obs)
    (ok : localDeviceOK base I v p GT HT valid o = true)
    (same : o.inner = outside (innerMessage base.pedersen v o.output)) :
    commonDeviceChecks (profile := p) base.pedersen v outside GT HT valid o := by
  classical
  unfold localDeviceOK at ok
  apply (nativeDeviceChecks_congr_hash p256_order_annihilates base.pedersen GT HT _ _ _ _ ?_).mp (of_decide_eq_true ok)
  exact congrArg InnerDigestSigning.p256Representative same

include indexFits in
private theorem commonMessage (c : Cache) (ext : ByteArray → BindingDigest)
    (seeds : SeedTable) (world : World limbs base.transfer.reps) (msg n hn : ByteArray)
    (ns : 16 ≤ n.size) (hs : 32 ≤ hn.size) :
    fillSHA c (sha (bbsOutside (fillSHA c ext) seeds) world) (deviceMessageAddress msg n hn) =
      fillSHA c ext (deviceMessageAddress msg n hn) := by
  let addr := deviceMessageAddress msg n hn
  have raw := world_device_message indexFits (bbsOutside (fillSHA c ext) seeds) world msg n hn ns hs
  have free : readFirst bbsTag addr = none := by
    cases e : readFirst bbsTag addr with
    | none => rfl
    | some d => exact (deviceMessage_ne_xmdBlock msg n hn ns hs d.val 1 bbsTag bbsTag_public
        ((readFirst_spec bbsTag addr d).mp e)).elim
  change sha _ world addr = bbsOutside _ seeds addr at raw
  have exterior : bbsOutside (fillSHA c ext) seeds addr = fillSHA c ext addr := by
    simp only [bbsOutside,joinFirst,free]
  change (c addr).getD (sha _ world addr) = (c addr).getD (ext addr)
  rw [raw,exterior]
  unfold fillSHA
  cases c addr <;> rfl

include indexFits in
private theorem deviceChecked (GT HT : TomPoint) (valid : base.transfer.Valid) (o : Obs)
    (ok : localDeviceOK base I v p GT HT valid o = true)
    (framed : ∃ t n hn, innerMessage base.pedersen v o.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size)
    (seen : worldFamily (fillSHA (fun k => PrefixHashRead.shaAt k reads) outside)
      (registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads) s w = some o) :
    commonDeviceChecks (profile := p) base.pedersen v (fillSHA (fun k => PrefixHashRead.shaAt k reads) outside) GT HT valid o := by
  classical
  let c := fun k => PrefixHashRead.shaAt k reads
  have same := registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ o seen
  have digest := congrArg InnerDigestNative.Observation.inner same
  change o.inner = fillSHA c (sha (bbsOutside (fillSHA c outside) s) w) (innerMessage base.pedersen v o.output) at digest
  obtain ⟨t,n,hn,shape,ns,hs⟩ := framed
  have agree : o.inner = fillSHA c outside (innerMessage base.pedersen v o.output) := by
    rw [digest,shape]
    exact commonMessage base indexFits c outside s w t n hn ns hs
  exact localDeviceOK_common base I v p (fillSHA c outside) GT HT valid o ok agree

private theorem paChoiceDiff {n m bits : Nat} {profile : Profile} (a b : ChallengeWords profile n m bits)
    (field : Option (PARoles profile) → ChallengeWords profile n m bits) (i : SMRound) (bit : a.smBit i ≠ b.smBit i)
    (separate : ∀ j, profile = .separatePA → paChallenge a (scheduledRound profile j) ≠ paChallenge (field (some j)) (scheduledRound profile j)) :
    paChallenge a i ≠ paChallenge b i ∨ paChallenge a i ≠ paChallenge (field (paChoice profile i)) i := by
  cases profile with
  | sharedBit =>
    left
    cases ha : a.smBit i <;> cases hb : b.smBit i <;> simp_all [paChallenge]
  | separatePA => exact Or.inr (separate i rfl)

include indexFits in
/-- At the shared successful schedule, the accepted physical pair and every
selected auxiliary first-passing observation give the registered native
recovery checks or a specific collision on the completed original table. -/
theorem historyMatched (valid : base.transfer.Valid) (GT HT : TomPoint) (a b : Obs)
    (framed : ∀ o : Obs, check o = true →
      ∃ t n hn, innerMessage base.pedersen v o.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size)
    (native : ∀ o, check o = true → localDeviceOK base I v p GT HT valid o = true) :
    let fit := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let roles := scheduledRound p
    let c := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA c outside
    let table := fillSHA c (sha (bbsOutside ext s) w)
    let z := historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads roles fit outside check s w xs ys
    let views := partnerViews a b z
    let words := fun o : Obs => (observationAnswer p valid o).2
    z.center = some a → check a = true → ¬z.deviceMiss →
    (∀ (j : Fin limbs) (i : Fin base.transfer.reps), c (transferAddress a.binding j i) = none) →
    (∀ i : Option (PARoles p), c (firstAddress table (roleInput (i.map roles) a.binding) (roleDST (i.map roles))) = none) →
    sharesAnchor base.pedersen v a.output b.output →
    commonDeviceChecks (profile := p) base.pedersen v ext GT HT valid b →
    (∃ i, (words a).smBit i ≠ (words b).smBit i) →
    MatchedSiblingChecks base.pedersen v ext GT HT valid views ∨
      selectedCollision base.pedersen v roles table parsed views := by
  classical
  intro fit roles c ext table z views words center centerOK found freeT freeF physAnchor physOK changed
  let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
  let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
  let rem := bbsOutside ext s
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let score := fun (z : Option Obs) => z.any check
  have original : F w = some a := center
  have passT (j : Fin limbs) : ∃ word, z.transfer j = some (word,some (views.transfer j)) ∧ check (views.transfer j) = true := by
    apply typedReturn a (z.transfer j) check (fun h => found (Or.inl ⟨j,h⟩))
    intro word o h
    exact (transferReadback roles fit indexFits ext raw score parsedRoot payload s w xs ys p shake j word o h).1
  have passF (i : Option (PARoles p)) : ∃ word, z.field i = some (word,some (views.field i)) ∧ check (views.field i) = true := by
    apply typedReturn a (z.field i) check (fun h => found (Or.inr ⟨i,h⟩))
    intro word o h
    exact (fieldReadback roles fit indexFits ext raw score parsedRoot payload s w xs ys i word o h).1
  by_cases coll : selectedCollision base.pedersen v roles table parsed views
  · exact Or.inr coll
  left
  let verified := commonDeviceChecks (profile := p) base.pedersen v ext GT HT valid
  let anchor := fun o : Obs => sharesAnchor base.pedersen v a.output o.output
  have certified (world : World limbs base.transfer.reps) (o : Obs) (hit : check o = true) (mem : F world = some o) :
      verified o := deviceChecked base I v parsed req source p pk nonce shake wallet tape reply reads indexFits outside s world GT HT valid o
        (native o hit) (framed o hit) mem
  have transfer (j : Fin limbs) : (anchor (views.transfer j) ∧ verified (views.transfer j)) ∧
      ∃ i, (words a).transfer j i ≠ (words (views.transfer j)).transfer j i := by
    obtain ⟨word,ret,ok⟩ := passT j
    obtain ⟨t,n,hn,shape,-⟩ := framed _ ok
    have read := historyTransfer base I v parsed req source p pk nonce shake wallet tape reply reads roles fit indexFits outside check s w xs ys
      a (views.transfer j) j word center ret (freeT j) ⟨t,n,hn,shape⟩
    have chosen := returnedTransfer roles fit ext raw score parsedRoot payload s w xs ys j word (some (views.transfer j)) ret
    exact ⟨⟨read.2.2.2.resolve_right (fun k => coll (Or.inr (Or.inl ⟨j,k⟩))),certified _ _ ok chosen.2.symm⟩,read.2.2.1⟩
  have field (i : Option (PARoles p)) : (anchor (views.field i) ∧ verified (views.field i)) ∧
      (match i.map roles with
       | none => fieldChallenge (words a).link ≠ fieldChallenge (words (views.field i)).link
       | some j => p = .separatePA → paChallenge (words a) j ≠ paChallenge (words (views.field i)) j) := by
    obtain ⟨word,ret,ok⟩ := passF i
    have read := historyField base I v parsed req source p pk nonce shake wallet tape reply reads roles fit indexFits outside check s w xs ys
      a (views.field i) i word center ret (freeF i) (framed _ ok)
    have chosen := returnedField roles fit ext raw score parsedRoot payload s w xs ys i word (some (views.field i)) ret
    refine ⟨⟨read.2.2.resolve_right ?_,certified _ _ ok chosen.2.symm⟩,read.2.1⟩
    intro k
    apply coll (Or.inr (Or.inr ⟨i,?_⟩))
    rcases k with inner | outer | bzero
    · exact Or.inl (Or.inl inner)
    · exact Or.inl (Or.inr outer)
    · exact Or.inr bzero
  obtain ⟨i,bit⟩ := changed
  exact ⟨certified w a centerOK original,⟨physAnchor,physOK⟩,fun j => (transfer j).1,fun j => (field j).1,
    fun j => (transfer j).2,(field none).2,i,bit,paChoiceDiff _ _ (fun j => words (views.field j)) i bit (fun j => (field (some j)).2)⟩

end DeviceBinding.AnonymousEnrollment.Search
