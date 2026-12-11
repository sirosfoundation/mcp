-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchParsedBudget
import DeviceBinding.AnonymousSearchPinnedWorld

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

/-- The non-role bytes take earlier replies immediately. The common raw
program also gives every earlier SHA reply priority for every selected role. -/
noncomputable def historyPartnersAt : Partners (Option (InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps)) R limbs base.transfer.reps :=
  partnersAt rounds fits (fillSHA (fun k => PrefixHashRead.shaAt k reads) outside)
    (registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads)
    (fun z => z.any check) parsedRoot (fun z => (z.map fun a => bbsPayload base.pedersen v a.output).getD ByteArray.empty) s w xs ys

private theorem fixedWords (table : ByteArray → BindingDigest) (o : Obs)
    (same : o = fixedObservation (profile := p) base.pedersen v table shake parsed o.output) :
    o.binding = selectedRoot base.pedersen v table parsed o.output ∧
      observationWords p (fits.trans (by decide)) o =
        projectedWords (limbs := limbs) (reps := base.transfer.reps) p base.transfer.bc fits table shake o.binding := by
  constructor
  · exact congrArg InnerDigestNative.Observation.binding same
  · conv_lhs => rw [same]
    rw [show o.binding = (fixedObservation (profile := p) base.pedersen v table shake parsed o.output).binding from
      congrArg InnerDigestNative.Observation.binding same]
    rfl

include indexFits in
/-- On a transfer row free in the actual prefix, the two registered reads
differ on an actual repetition even when other limb rows are partially
pinned. All hash-collision alternatives refer to the completed original. -/
theorem historyTransfer (a b : Obs) (j : Fin limbs) (word : TransferBlock base.transfer.reps)
    (center : (historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads rounds fits outside check s w xs ys).center = some a)
    (found : (historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads rounds fits outside check s w xs ys).transfer j =
      some (word,some b))
    (fresh : ∀ i : Fin base.transfer.reps, PrefixHashRead.shaAt (transferAddress a.binding j i) reads = none)
    (framed : ∃ t n hn, innerMessage base.pedersen v b.output = deviceMessageAddress t n hn) :
    let oa := observationWords p (fits.trans (by decide)) a
    let ob := observationWords p (fits.trans (by decide)) b
    let c := fun k => PrefixHashRead.shaAt k reads
    let table := fillSHA c (sha (bbsOutside (fillSHA c outside) s) w)
    check b = true ∧ a.binding = b.binding ∧ (∃ i, (oa.transfer j i) ≠ ob.transfer j i) ∧
      ((v.device.statement a.output = v.device.statement b.output ∧ v.device.first a.output = v.device.first b.output) ∨
        collideAt table (innerMessage base.pedersen v a.output) (innerMessage base.pedersen v b.output) ∨
        collideAt table (outerInput base.pedersen v table parsed a.output) (outerInput base.pedersen v table parsed b.output)) := by
  intro oa ob c table
  let ext := fillSHA c outside
  let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
  let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
  let rem := bbsOutside ext s
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let score := fun (z : Option Obs) => z.any check
  change F w = some a at center
  have pick := returnedTransfer rounds fits ext raw score parsedRoot payload s w xs ys j word (some b) found
  have diff := transferReadback rounds fits indexFits ext raw score parsedRoot payload s w xs ys p shake j word (some b) found
  dsimp only at pick diff
  have hw : worldFamily ext raw s w = some a := center
  rw [hw] at pick diff
  let changed := transferWorld w a.binding j word
  have seen : F changed = some b := pick.2.symm
  have orig := fixedWords base I v parsed p shake fits table a
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ a center)
  have rep := fixedWords base I v parsed p shake fits (fillSHA c (sha rem changed)) b
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ b seen)
  have same : b.binding = a.binding := diff.2.1
  refine ⟨diff.1,same.symm,?_,?_⟩
  · dsimp only [oa,ob]
    rw [orig.2,rep.2,same]
    simp only [table,fillWorld_transferWords fits c p _ shake a.binding j fresh]
    simpa only [ext, rem, changed, parsedRoot,Option.map_some,Option.getD_some,same] using diff.2.2
  · let exterior := bbsOutside (fillSHA c ext) (fillSeeds c bbsTag s)
    let originalWorld := fillWorld c w
    have originalTable : table = sha exterior originalWorld := fillWorld_sha indexFits c ext s w
    have updated : fillSHA c (sha rem changed) = sha exterior (transferWorld originalWorld a.binding j word) := by
      exact (fillWorld_sha indexFits c ext s changed).trans (congrArg (sha exterior) (fillWorld_transfer c w a.binding j word fresh))
    have equality := orig.1.symm.trans (same.symm.trans rep.1)
    rw [originalTable,updated] at equality
    rw [originalTable]
    exact AuxiliaryTransfer.same_anchor_of_transfer_replay base.pedersen v indexFits _ originalWorld.1
      (transferWorld originalWorld a.binding j word).1 parsed a.output b.output framed equality

include indexFits in
/-- The selected B1 address is fresh in the recorded prefix. Other sites,
including the B0 and B2 addresses, may already appear in that history. -/
theorem historyField (a b : Obs) (i : Option R) (word : BindingDigest)
    (center : (historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads rounds fits outside check s w xs ys).center = some a)
    (found : (historyPartnersAt base I v parsed req source p pk nonce shake wallet tape reply reads rounds fits outside check s w xs ys).field i =
      some (word,some b))
    (fresh : let c := fun k => PrefixHashRead.shaAt k reads
             let table := fillSHA c (sha (bbsOutside (fillSHA c outside) s) w)
             c (firstAddress table (roleInput (i.map rounds) a.binding) (roleDST (i.map rounds))) = none)
    (framed : ∃ t n hn, innerMessage base.pedersen v b.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    let oa := observationWords p (fits.trans (by decide)) a
    let ob := observationWords p (fits.trans (by decide)) b
    let c := fun k => PrefixHashRead.shaAt k reads
    let table := fillSHA c (sha (bbsOutside (fillSHA c outside) s) w)
    let r := i.map rounds
    check b = true ∧
      (match r with
        | none => fieldChallenge oa.link ≠ fieldChallenge ob.link
        | some idx => p = .separatePA → paChallenge oa idx ≠ paChallenge ob idx) ∧
      ((v.device.statement a.output = v.device.statement b.output ∧ v.device.first a.output = v.device.first b.output) ∨
        collideAt table (innerMessage base.pedersen v a.output) (innerMessage base.pedersen v b.output) ∨
        collideAt table (outerInput base.pedersen v table parsed a.output) (outerInput base.pedersen v table parsed b.output) ∨
        collideAt table (b0Key (roleInput r a.binding) (roleDST r)) (b0Key (roleInput r b.binding) (roleDST r))) := by
  intro oa ob c table r
  let ext := fillSHA c outside
  let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
  let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
  let rem := bbsOutside ext s
  let rt := sha rem w
  let score := fun (z : Option Obs) => z.any check
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  change F w = some a at center
  have pick := returnedField rounds fits ext raw score parsedRoot payload s w xs ys i word (some b) found
  have diff := fieldReadback rounds fits indexFits ext raw score parsedRoot payload s w xs ys i word (some b) found
  dsimp only at pick diff
  have hw : worldFamily ext raw s w = some a := center
  rw [hw] at pick diff
  let changed := fieldWorld rem w a.binding r word
  have seen : F changed = some b := pick.2.symm
  let rt' := sha rem changed
  let target := fillSHA c rt'
  have orig := fixedWords base I v parsed p shake fits table a
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ a center)
  have rep := fixedWords base I v parsed p shake fits target b
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ b seen)
  have rawDiff : derivedField rt' r b.binding ≠ derivedField rt r a.binding := diff.2.1
  have site := role_partner_site indexFits rem F score parsedRoot w r xs.2 word pick.1
  change firstAddress rt (roleInput r (parsedRoot (F w))) (roleDST r) =
    firstAddress (sha rem (fieldWorld rem w (parsedRoot (F w)) r word))
      (roleInput r (parsedRoot (F (fieldWorld rem w (parsedRoot (F w)) r word)))) (roleDST r) at site
  rw [center] at site
  change firstAddress rt (roleInput r a.binding) (roleDST r) =
    firstAddress rt' (roleInput r (parsedRoot (F changed))) (roleDST r) at site
  rw [seen] at site
  change firstAddress rt (roleInput r a.binding) (roleDST r) =
    firstAddress rt' (roleInput r b.binding) (roleDST r) at site
  have knownTag (j : Fin 3) : deviceFieldDST j ∈ publicXmdTags :=
    List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  have known : roleDST r ∈ publicXmdTags := by cases r <;> apply knownTag
  have addr := fillWorld_firstAddress indexFits c outside s w (roleInput r a.binding) _ known
  have addr' := fillWorld_firstAddress indexFits c outside s changed (roleInput r b.binding) _ known
  change firstAddress table (roleInput r a.binding) (roleDST r) = firstAddress rt _ _ at addr
  change firstAddress target (roleInput r b.binding) (roleDST r) = firstAddress rt' _ _ at addr'
  change c (firstAddress table (roleInput r a.binding) (roleDST r)) = none at fresh
  have oldFree := fresh
  rw [addr] at oldFree
  have newFree := oldFree
  rw [site] at newFree
  have expand := fillWorld_expand indexFits c outside s w (roleInput r a.binding) _ known oldFree
  have expand' := fillWorld_expand indexFits c outside s changed (roleInput r b.binding) _ known newFree
  have val : derivedField target r b.binding ≠ derivedField table r a.binding := by
    unfold derivedField
    rw [show fixedExpand target _ _ = fixedExpand rt' _ _ from expand',
      show fixedExpand table _ _ = fixedExpand rt _ _ from expand]
    exact rawDiff
  refine ⟨diff.1,?_,?_⟩
  · dsimp only [oa,ob]
    rw [orig.2,rep.2]
    cases hr : r with
    | none => rw [hr] at val; exact Ne.symm val
    | some idx =>
      intro hp
      subst p
      rw [hr] at val
      exact Ne.symm val
  · have rawMove := fill_at_address indexFits rem w r (roleInput r a.binding) word
    change rt' = Function.update rt (firstAddress rt (roleInput r a.binding) (roleDST r)) word at rawMove
    have move : target = Function.update table (firstAddress table (roleInput r a.binding) (roleDST r)) word := by
      change fillSHA c rt' = _
      rw [rawMove,fillSHA_update c _ _ word oldFree,addr]
    have hb : b.binding = selectedRoot base.pedersen v
        (Function.update table (firstAddress table (roleInput r a.binding) (roleDST r)) word) parsed b.output := by
      rw [← move]
      exact rep.1
    have effSite := addr.trans (site.trans addr'.symm)
    have result := same_site_anchor_or_collision base.pedersen v table r parsed a.output b.output word framed
    dsimp only at result
    rw [← orig.1, ← hb] at result
    exact result (by simpa only [move] using effSite)

end DeviceBinding.AnonymousEnrollment.Search
