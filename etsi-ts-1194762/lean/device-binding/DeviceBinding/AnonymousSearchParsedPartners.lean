-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAuxiliaryReadback

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {R : Type} {L limbs coreCount T U V : Nat}

variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp RawSHA ByteArray)
variable (rounds : R → SMRound) (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U) (ys : Fin V → BindingDigest)

def parsedRoot {Out : Type} {n m : Nat} (o : Option (InnerDigestNative.Observation Out n m)) : BindingDigest :=
  (o.map (·.binding)).getD 0

noncomputable def parsedPartnersAt : Partners (Option (InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps)) R limbs base.transfer.reps :=
  partnersAt rounds fits outside (registeredRaw base I v parsed req source p pk nonce shake wallet)
    (fun z => z.any check) parsedRoot (fun z => (z.map fun a => bbsPayload base.pedersen v a.output).getD ByteArray.empty) s w xs ys

include indexFits in
/-- The selected transfer replay actually read a different challenge on the
same limb. At the registered original and sibling bytes, the device statement
and first message agree or one of two explicit original SHA inputs collides. -/
theorem parsedTransfer (a b : Obs) (j : Fin limbs) (word : TransferBlock base.transfer.reps)
    (center : (parsedPartnersAt base I v parsed req source p pk nonce shake wallet rounds fits outside check s w xs ys).center = some a)
    (found : (parsedPartnersAt base I v parsed req source p pk nonce shake wallet rounds fits outside check s w xs ys).transfer j =
      some (word,some b))
    (framed : ∃ t n hn, innerMessage base.pedersen v b.output = deviceMessageAddress t n hn) :
    let oa := observationWords p (fits.trans (by decide)) a
    let ob := observationWords p (fits.trans (by decide)) b
    let table := sha (bbsOutside outside s) w
    check b = true ∧ a.binding = b.binding ∧ (∃ i, (oa.transfer j i) ≠ ob.transfer j i) ∧
      ((v.device.statement a.output = v.device.statement b.output ∧ v.device.first a.output = v.device.first b.output) ∨
        collideAt table (innerMessage base.pedersen v a.output) (innerMessage base.pedersen v b.output) ∨
        collideAt table (outerInput base.pedersen v table parsed a.output) (outerInput base.pedersen v table parsed b.output)) := by
  intro oa ob table
  let raw := registeredRaw base I v parsed req source p pk nonce shake wallet
  let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) outside raw s
  let rem := bbsOutside outside s
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let score := fun (z : Option Obs) => z.any check
  change F w = some a at center
  have pick := returnedTransfer rounds fits outside raw score parsedRoot payload s w xs ys j word (some b) found
  have diff := transferReadback rounds fits indexFits outside raw score parsedRoot payload s w xs ys p shake j word (some b) found
  dsimp only at pick diff
  have hw : worldFamily outside raw s w = some a := center
  rw [hw] at pick diff
  let changed := transferWorld w a.binding j word
  have seen : F changed = some b := pick.2.symm
  have orig := registeredRaw_words base I v parsed req source p pk nonce table shake wallet fits a center
  have rep := registeredRaw_words base I v parsed req source p pk nonce (sha rem changed) shake wallet fits b seen
  have different : ∃ i, oa.transfer j i ≠ ob.transfer j i := by
    dsimp only [oa,ob]
    rw [orig.2,rep.2]
    simpa only [table,rem,changed,parsedRoot,Option.map_some, Option.getD_some] using diff.2.2
  have same : b.binding = a.binding := diff.2.1
  refine ⟨diff.1,same.symm,different,?_⟩
  have atRoot := orig.1.symm.trans (same.symm.trans rep.1)
  exact AuxiliaryTransfer.same_anchor_of_transfer_replay base.pedersen v indexFits _ w.1 changed.1 parsed
    a.output b.output framed atRoot

include indexFits in
/-- The link or separate-PA replay changes the field element actually read by
the registered native verifier. Its anchor is the retained original's, except
for the two message/root collisions or the explicit B0 collision. -/
theorem parsedField (a b : Obs) (i : Option R) (word : BindingDigest)
    (center : (parsedPartnersAt base I v parsed req source p pk nonce shake wallet rounds fits outside check s w xs ys).center = some a)
    (found : (parsedPartnersAt base I v parsed req source p pk nonce shake wallet rounds fits outside check s w xs ys).field i =
      some (word,some b))
    (framed : ∃ t n hn, innerMessage base.pedersen v b.output = deviceMessageAddress t n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    let oa := observationWords p (fits.trans (by decide)) a
    let ob := observationWords p (fits.trans (by decide)) b
    let table := sha (bbsOutside outside s) w
    let r := i.map rounds
    check b = true ∧
      (match r with
        | none => fieldChallenge oa.link ≠ fieldChallenge ob.link
        | some idx => p = .separatePA → paChallenge oa idx ≠ paChallenge ob idx) ∧
      ((v.device.statement a.output = v.device.statement b.output ∧ v.device.first a.output = v.device.first b.output) ∨
        collideAt table (innerMessage base.pedersen v a.output) (innerMessage base.pedersen v b.output) ∨
        collideAt table (outerInput base.pedersen v table parsed a.output) (outerInput base.pedersen v table parsed b.output) ∨
        collideAt table (b0Key (roleInput r a.binding) (roleDST r)) (b0Key (roleInput r b.binding) (roleDST r))) := by
  intro oa ob table r
  let raw := registeredRaw base I v parsed req source p pk nonce shake wallet
  let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) outside raw s
  let rem := bbsOutside outside s
  let score := fun (z : Option Obs) => z.any check
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  change F w = some a at center
  have pick := returnedField rounds fits outside raw score parsedRoot payload s w xs ys i word (some b) found
  have diff := fieldReadback rounds fits indexFits outside raw score parsedRoot payload s w xs ys i word (some b) found
  dsimp only at pick diff
  have hw : worldFamily outside raw s w = some a := center
  rw [hw] at pick diff
  let changed := fieldWorld rem w a.binding r word
  have seen : F changed = some b := pick.2.symm
  have orig := registeredRaw_words base I v parsed req source p pk nonce table shake wallet fits a center
  have rep := registeredRaw_words base I v parsed req source p pk nonce (sha rem changed) shake wallet fits b seen
  have val : derivedField (sha rem changed) r b.binding ≠ derivedField table r a.binding := diff.2.1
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
  · have site := role_partner_site indexFits rem F score parsedRoot w r xs.2 word pick.1
    change firstAddress table (roleInput r (parsedRoot (F w))) (roleDST r) =
      firstAddress (sha rem (fieldWorld rem w (parsedRoot (F w)) r word))
        (roleInput r (parsedRoot (F (fieldWorld rem w (parsedRoot (F w)) r word)))) (roleDST r) at site
    rw [center] at site
    change firstAddress table (roleInput r a.binding) (roleDST r) =
      firstAddress (sha rem changed) (roleInput r (parsedRoot (F changed))) (roleDST r) at site
    rw [seen] at site
    have move := fill_at_address indexFits rem w r (roleInput r a.binding) word
    change sha rem changed = Function.update table (firstAddress table (roleInput r a.binding) (roleDST r)) word at move
    change firstAddress table (roleInput r a.binding) (roleDST r) =
      firstAddress (sha rem changed) (roleInput r b.binding) (roleDST r) at site
    have hb : b.binding = selectedRoot base.pedersen v
        (Function.update table (firstAddress table (roleInput r a.binding) (roleDST r)) word) parsed b.output := by
      rw [← move]
      exact rep.1
    have result := same_site_anchor_or_collision base.pedersen v table r parsed a.output b.output word framed
    dsimp only at result
    rw [← orig.1, ← hb] at result
    exact result (by simpa only [move] using site)

end DeviceBinding.AnonymousEnrollment.Search
