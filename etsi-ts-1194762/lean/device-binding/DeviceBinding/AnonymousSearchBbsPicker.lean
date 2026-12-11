-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativePicker
import DeviceBinding.AnonymousBbsPartnerReadback

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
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

/-- A BBS row supplies its own retained B0 seed. Both scalar challenges are
the actual native reads. The test only inspects public row data. -/
def bbsMatch (c : Center) (a : Obs) (b : Option Obs) (record : Option Center) : Bool :=
  b.any fun o => check o && record.any (fun z => decide (z.bbsSeed = c.bbsSeed)) && decide (o.scalars 0 ≠ a.scalars 0)

def nativeBbs (c : Center) (a : Obs) (view : A → Option Obs) (seed : A → Option Center)
    (rows : List A) : Option (Fin V × A) :=
  nativeTrial (fun i => (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : PhaseIndex limbs S T U V))
    (fun z => bbsMatch base check c a (view z) (seed z)) (taggedRows p c rows)

include indexFits in
/-- Each registered row's public seed agrees with the BBS search even if
the B0 input appeared in the prefix. -/
theorem effectiveBbsSeed (c : SharedShaXmd.Cache) (m : ByteArray) :
    let ext := fillSHA c outside
    let table := sha (bbsOutside ext s) w
    (fillSHA c table) (b0Key m bbsTag) = (sha ext w) (b0Key m bbsTag) := by
  intro ext table
  have addr := fillWorld_firstAddress indexFits c outside s w m bbsTag bbsTag_public
  have keep : (fillSHA c table) (b0Key m bbsTag) = table (b0Key m bbsTag) :=
    blockKey_digest_injective 1 bbsTag addr
  rw [keep]
  change sha (bbsOutside ext s) w _ = _
  rw [sha_bbsOutside indexFits]
  have clear : readFirst bbsTag (b0Key m bbsTag) = none := by
    cases h : readFirst bbsTag (b0Key m bbsTag) with
    | none => rfl
    | some d => exact (b0Key_ne_blockKey m bbsTag d.val 1 ((readFirst_spec bbsTag _ d).mp h)).elim
  simp only [joinFirst,clear]

include indexFits in
private theorem effectiveBbsScalar (c : SharedShaXmd.Cache) (a : Obs) :
    let ext := fillSHA c outside
    let rb := sha ext w
    let table := sha (bbsOutside ext s) w
    let d := rb (bbsB0Address base.pedersen v a)
    c (blockKey d.val 1 bbsTag) = none →
    a = fixedObservation (profile := p) base.pedersen v (fillSHA c table) shake parsed a.output →
    a.scalars 0 = bbsProject rb d (s d) := by
  intro ext rb table d fresh fixed
  let msg := bbsPayload base.pedersen v a.output
  have addr := fillWorld_firstAddress indexFits c outside s w msg bbsTag bbsTag_public
  have seed := effectiveBbsSeed base indexFits outside s w c msg
  change firstAddress (fillSHA c table) msg bbsTag = firstAddress table msg bbsTag at addr
  have rawAddr : firstAddress table msg bbsTag = blockKey d.val 1 bbsTag := by
    rw [← addr]
    exact congrArg (fun z : BindingDigest => blockKey z.val 1 bbsTag) seed
  have expand := fillWorld_expand indexFits c outside s w msg bbsTag bbsTag_public (rawAddr.symm ▸ fresh)
  have scalar := congrFun (congrArg InnerDigestNative.Observation.scalars fixed) 0
  change a.scalars 0 = bbsScalarView (toFieldWord (fixedExpand (fillSHA c table) msg bbsTag)) at scalar
  rw [scalar,show fixedExpand (fillSHA c table) msg bbsTag = fixedExpand table msg bbsTag from expand]
  exact fixed_bbs_scalar (profile := p) base.pedersen v indexFits ext s w shake parsed a.output

include indexFits in
/-- A trial with a different seed is rejected regardless of whether its own
B1 is fresh. At the selected seed, native readback gives exact agreement. -/
theorem bbsMatch_eq (c : Center) (a : Obs) (word : BindingDigest) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA cache outside
    let rb := sha ext w
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := fun t => worldFamily ext raw t w
    let payload := fun z : Option Obs => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
    let seed := fun z => rb (b0Key (payload z) bbsTag)
    let changed := Function.update s c.bbsSeed word
    let candidate := F changed
    F s = some a → c.bbsSeed = seed (some a) → cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
    bbsMatch base check c a candidate (candidate.map fun o => ⟨o.binding,seed (some o)⟩) =
      partnerTest F (fun z => z.any check) seed (bbsProject rb) s word := by
  intro cache ext rb raw F payload seed changed candidate center selected fresh
  let allowed := fun d : BindingDigest => cache (blockKey d.val 1 bbsTag)
  have d0 : allowed (seed (some a)) = none := (congrArg allowed selected.symm).trans fresh
  have original := effectiveBbsScalar base I v parsed p shake indexFits outside s w cache a d0
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads (sha (bbsOutside ext s) w) a center)
  change a.scalars 0 = bbsProject rb (seed (some a)) (s (seed (some a))) at original
  rw [← selected] at original
  unfold partnerTest
  rw [center,← selected]
  change bbsMatch base check c a candidate (candidate.map _) =
    (decide (word ≠ s c.bbsSeed) && candidate.any check && decide (seed candidate = c.bbsSeed) &&
      decide (bbsProject rb c.bbsSeed word ≠ bbsProject rb c.bbsSeed (s c.bbsSeed)))
  cases actual : candidate with
  | none => simp [bbsMatch]
  | some b =>
    by_cases same : seed (some b) = c.bbsSeed
    · have free : allowed (seed (some b)) = none := (congrArg allowed same).trans fresh
      have sibling := effectiveBbsScalar base I v parsed p shake indexFits outside changed w cache b free
        (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads (sha (bbsOutside ext changed) w) b actual)
      change b.scalars 0 = bbsProject rb (seed (some b)) (Function.update s c.bbsSeed word (seed (some b))) at sibling
      rw [same,Function.update_self] at sibling
      simp only [bbsMatch,Option.map_some,Option.any_some,same,decide_true,Bool.and_true,sibling,original]
      by_cases eq : word = s c.bbsSeed
      · simp [eq]
      · simp [eq]
    · simp [bbsMatch,same]

theorem memBbsChoice (c : Center) (i : Fin V) :
    (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : Ix) ∈ choices p S T U V c := by simp [choices]

include indexFits in
/-- Given each actual registered projection and its recorded seed, select
the full physical BBS row at exactly the first analytic passing index. -/
theorem nativeBbs_index (report : PhaseIndex limbs S T U V → A) (project : A → Option Obs) (record : A → Option Center)
    (center : A → Option Center) (c : Center) (a : Obs) (ys : Fin V → BindingDigest)
    (accepted : center (report (.inl ())) = some c) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA cache outside
    let rb := sha ext w
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := fun t => worldFamily ext raw t w
    let payload := fun z : Option Obs => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
    let seed := fun z => rb (b0Key (payload z) bbsTag)
    let q := fun i : Fin V => (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : PhaseIndex limbs S T U V)
    let rows := evalCollect report (selectOriginal center p S T U V) ((choices (limbs := limbs) p S T U V c).length+1) 0 []
    F s = some a → c.bbsSeed = seed (some a) → cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
    (∀ i, project (report (q i)) = F (Function.update s c.bbsSeed (ys i))) →
    (∀ i, record (report (q i)) = (project (report (q i))).map fun o => ⟨o.binding,seed (some o)⟩) →
    nativeBbs (S := S) (T := T) (U := U) base p check c a project record rows =
      (firstPassing (fun i => partnerTest F (fun z => z.any check) seed (bbsProject rb) s (ys i)) id).map
        (fun i => (i,report (q i))) := by
  intro cache ext rb raw F payload seed q rows orig same free observed records
  have law := nativeTrial_exact report center p c accepted q (memBbsChoice p c)
    (fun z => bbsMatch base check c a (project z) (record z))
  dsimp only at law
  change nativeTrial q _ (taggedRows p c rows) = _
  rw [law]
  congr 2
  funext i
  rw [records,observed]
  exact bbsMatch_eq base I v parsed req source p pk nonce shake wallet tape reply reads indexFits outside check s w c a (ys i) orig same free

include indexFits in
/-- The selected row's scalar proof is compatible with the original BBS
statement, or its two actual B0 preimages collide on the original SHA. -/
theorem bbsMatch_pair_or_collision (cache : SharedShaXmd.Cache) (c : Center) (a b : Obs)
    (localCheck : ∀ o, check o = true → localBbsOK base.pedersen v o = true) (accepted : check a = true) :
    let ext := fillSHA cache outside
    let rb := sha ext w
    let table := fillSHA cache (sha (bbsOutside ext s) w)
    let hash := fun o : Obs => rb (bbsB0Address base.pedersen v o)
    c.bbsSeed = hash a → bbsMatch base check c a (some b) (some ⟨b.binding,hash b⟩) = true →
    BbsPairAt base.pedersen v a ((v.scalar 0).proof b.output) ∨
      collideAt table (bbsB0Address base.pedersen v b) (bbsB0Address base.pedersen v a) := by
  intro ext rb table hash seed hit
  simp only [bbsMatch,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at hit
  apply localBbsPair_or_collision base.pedersen v table a b (localCheck a accepted) (localCheck b hit.1.1) _ hit.2
  have one (o : Obs) : table (bbsB0Address base.pedersen v o) = hash o :=
    effectiveBbsSeed base indexFits outside s w cache _
  rw [one,one]
  exact hit.1.2.trans seed

end DeviceBinding.AnonymousEnrollment.Search
