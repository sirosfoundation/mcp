-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPinnedPartners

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

/-- Public per-row test on the retained registered challenges. -/
def transferMatch (a : Obs) (j : Fin limbs) (row : Option Obs) : Bool :=
  row.any fun b => check b && decide (b.binding = a.binding) &&
    decide ((observationWords p (fits.trans (by decide)) b).transfer j ≠ (observationWords p (fits.trans (by decide)) a).transfer j)

def observedRole (a : Obs) : Option (PARoles p) → Nat
  | none => fieldChallenge (observationWords p (fits.trans (by decide)) a).link
  | some i => paChallenge (observationWords p (fits.trans (by decide)) a) (scheduledRound p i)

/-- Equality of registered binding roots can be tested using only row data.
An analytic XMD match with distinct roots exposes the specific B0 collision. -/
def fieldMatch (a : Obs) (r : Option (PARoles p)) (row : Option Obs) : Bool :=
  row.any fun b => check b && decide (b.binding = a.binding) &&
    decide (observedRole base p fits b r ≠ observedRole base p fits a r)

private theorem roleDST_public (r : Option SMRound) : roleDST r ∈ publicXmdTags := by
  have known (j : Fin 3) : deviceFieldDST j ∈ publicXmdTags :=
    List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
  cases r <;> apply known

include indexFits in
private theorem observedTransferWorld (c : Cache) (ext : ByteArray → BindingDigest) (seeds : SeedTable)
    (world : World limbs base.transfer.reps) (a : Obs) (j : Fin limbs)
    (fresh : ∀ i : Fin base.transfer.reps, c (transferAddress a.binding j i) = none)
    (fixed : a = fixedObservation (profile := p) base.pedersen v (fillSHA c (sha (bbsOutside ext seeds) world)) shake parsed a.output) :
    (observationWords p (fits.trans (by decide)) a).transfer j = limbChallenge base.transfer.bc fits (world.1 (a.binding,j)) := by
  let table := sha (bbsOutside ext seeds) world
  have words : observationWords p (fits.trans (by decide)) a =
      projectedWords (limbs := limbs) (reps := base.transfer.reps) p base.transfer.bc fits (fillSHA c table) shake a.binding := by
    conv_lhs => rw [fixed]
    rw [show a.binding = (fixedObservation (profile := p) base.pedersen v (fillSHA c table) shake parsed a.output).binding from
      congrArg InnerDigestNative.Observation.binding fixed]
    rfl
  rw [words,fillWorld_transferWords fits c p table shake a.binding j fresh]
  exact transfer_projection p fits indexFits _ _ _ _ _

include indexFits in
private theorem observedFieldWorld (c : Cache) (ext : ByteArray → BindingDigest) (seeds : SeedTable)
    (world : World limbs base.transfer.reps) (a : Obs) (role : Option (PARoles p)) :
    let r := role.map (scheduledRound p)
    let table := sha (bbsOutside (fillSHA c ext) seeds) world
    c (firstAddress table (roleInput r a.binding) (roleDST r)) = none →
    a = fixedObservation (profile := p) base.pedersen v (fillSHA c table) shake parsed a.output →
    observedRole base p fits a role = derivedField table r a.binding := by
  intro r table free fixed
  have words : observationWords p (fits.trans (by decide)) a =
      projectedWords (limbs := limbs) (reps := base.transfer.reps) p base.transfer.bc fits (fillSHA c table) shake a.binding := by
    conv_lhs => rw [fixed]
    rw [show a.binding = (fixedObservation (profile := p) base.pedersen v (fillSHA c table) shake parsed a.output).binding from
      congrArg InnerDigestNative.Observation.binding fixed]
    rfl
  have projected : observedRole base p fits a role = derivedField (fillSHA c table) r a.binding := by
    dsimp only [r]
    cases role with
    | none => simp only [observedRole,words,Option.map_none,projected_link]
    | some j =>
      simp only [observedRole,words,Option.map_some]
      cases p with
      | sharedBit => exact nomatch j
      | separatePA => rfl
  rw [projected]
  unfold derivedField
  rw [show fixedExpand (fillSHA c table) _ _ = fixedExpand table _ _ from
    fillWorld_expand indexFits c ext seeds world _ _ (roleDST_public r) free]

include indexFits in
/-- Each physical transfer trial has exactly the analytic predicate, including
the refusal case, on a fresh retained row. -/
theorem transferMatch_eq (a : Obs) (j : Fin limbs) (word : TransferBlock base.transfer.reps) :
    let c := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA c outside
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
    F w = some a → (∀ i : Fin base.transfer.reps, c (transferAddress a.binding j i) = none) →
    transferMatch base p fits check a j (F (transferWorld w a.binding j word)) =
      transferTest fits F (fun z => z.any check) parsedRoot w j word := by
  intro c ext raw F center free
  let world := transferWorld w a.binding j word
  have ow := observedTransferWorld base I v parsed p shake fits indexFits c ext s w a j free
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ a center)
  have old := w.1 (a.binding,j)
  cases seen : F world with
  | none =>
    simp only [transferTest,partnerTest,center,parsedRoot,Option.map_some,Option.getD_some]
    change false = (_ && (F world).any check && _ && _)
    simp [seen]
  | some b =>
    simp only [transferTest,partnerTest,center,parsedRoot,Option.map_some,Option.getD_some]
    change transferMatch base p fits check a j (some b) = (decide (word ≠ w.1 (a.binding,j)) &&
      (F world).any check && decide ((((F world).map (·.binding)).getD 0,j) = (a.binding,j)) && _)
    rw [seen]
    by_cases roots : b.binding = a.binding
    · have rep := observedTransferWorld base I v parsed p shake fits indexFits c ext s world b j (roots.symm ▸ free)
        (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ b seen)
      rw [roots] at rep
      change (observationWords p _ b).transfer j = limbChallenge _ fits ((Function.update w.1 (a.binding,j) word) (a.binding,j)) at rep
      rw [Function.update_self] at rep
      simp only [transferMatch,Option.any_some,Option.map_some,Option.getD_some,roots,rep,ow,decide_true,Bool.and_true]
      by_cases eq : word = w.1 (a.binding,j)
      · simp [eq]
      · simp [eq]
    · simp [transferMatch,roots]

include indexFits in
private theorem roleBool {B : Type} (ext : ByteArray → BindingDigest)
    (F : World limbs base.transfer.reps → B) (score : B → Bool) (root : B → BindingDigest)
    (r : Option SMRound) (word : BindingDigest) :
    let rem := roleRemainder ext w r
    let seed := fun o => rem (b0Key (roleInput r (root o)) (roleDST r))
    let changed := fieldWorld ext w (root (F w)) r word
    roleTest ext F score root w r word = true ↔ score (F changed) = true ∧ seed (F changed) = seed (F w) ∧
      derivedField (sha ext changed) r (root (F changed)) ≠ derivedField (sha ext w) r (root (F w)) := by
  intro rem seed changed
  have original : fillRole w r (roleTable w r) = w := by cases r <;> rfl
  have baseTable : sha ext w = joinFirst rem (roleDST r) (roleTable w r) := by
    simpa only [original] using fill_sha indexFits ext w r (roleTable w r)
  constructor
  · intro test
    apply role_partner_witness indexFits ext F score root w r (fun _ : Fin 1 => word) word
    simp [firstPassing,List.ofFn_succ,test]
  · rintro ⟨ok,same,diff⟩
    simp only [roleTest,xmdTest,partnerTest,Bool.and_eq_true,decide_eq_true_eq,original]
    unfold derivedField at diff
    rw [baseTable,show sha ext changed = _ from fill_sha indexFits ext w r _] at diff
    have nd := (changed_iff_observed rem (roleDST r) (roleTable w r) word
      (roleInput r (root (F w))) (roleInput r (root (F changed))) same).mpr diff
    exact ⟨⟨⟨fun eq => nd (by rw [eq]),ok⟩,same⟩,nd⟩

include indexFits in
/-- Each physical field trial has the analytic predicate, unless the original
B0 inputs for the actual two returned roots exhibit a SHA collision. -/
theorem fieldMatch_eq_or_collision (a : Obs) (role : Option (PARoles p)) (word : BindingDigest) :
    let c := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA c outside
    let rem := bbsOutside ext s
    let table := sha rem w
    let r := role.map (scheduledRound p)
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let F := worldFamily (limbs := limbs) (reps := base.transfer.reps) ext raw s
    let changed := fieldWorld rem w a.binding r word
    F w = some a → c (firstAddress (fillSHA c table) (roleInput r a.binding) (roleDST r)) = none →
    fieldMatch base p fits check a role (F changed) = roleTest rem F (fun z => z.any check) parsedRoot w r word ∨
      ∃ b, F changed = some b ∧ collideAt (fillSHA c table) (b0Key (roleInput r a.binding) (roleDST r))
          (b0Key (roleInput r b.binding) (roleDST r)) := by
  intro c ext rem table r raw F changed center fresh
  let score := fun z : Option Obs => z.any check
  let output := F changed
  let msg := roleInput r a.binding
  let dst := roleDST r
  let cut := firstAddress table msg dst
  let predicate := roleTest rem F score parsedRoot w r word
  have known := roleDST_public r
  have addr := fillWorld_firstAddress indexFits c outside s w msg dst known
  change firstAddress (fillSHA c table) msg dst = cut at addr
  change c (firstAddress (fillSHA c table) msg dst) = none at fresh
  have free : c cut = none := addr ▸ fresh
  have move := fill_at_address indexFits rem w r msg word
  change sha rem changed = Function.update table cut word at move
  have unchanged : firstAddress (sha rem changed) msg dst = cut := by
    rw [move]
    change blockKey ((Function.update table (blockKey (table (b0Key msg dst)).val 1 dst) word) (b0Key msg dst)).val 1 dst = _
    rw [Function.update_of_ne (b0Key_ne_blockKey msg dst _ 1)]
    rfl
  have original := observedFieldWorld base I v parsed p shake fits indexFits c outside s w a role free
    (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ a center)
  have spec := roleBool base indexFits w rem F score parsedRoot r word
  dsimp only at spec
  rw [center] at spec
  change predicate = true ↔ score (F changed) = true ∧
    (roleRemainder rem w r) (b0Key (roleInput r (parsedRoot (F changed))) dst) = (roleRemainder rem w r) (b0Key msg dst) ∧
    derivedField (sha rem changed) r (parsedRoot (F changed)) ≠ derivedField table r a.binding at spec
  cases seen : F changed with
  | none =>
    left
    change false = predicate
    apply Eq.symm
    exact Bool.eq_false_iff.mpr (fun h => by simpa [score,seen] using (spec.mp h).1)
  | some b =>
    by_cases roots : b.binding = a.binding
    · left
      have newFree : c (firstAddress (sha rem changed) (roleInput r b.binding) dst) = none := by
        rw [roots,unchanged]
        exact free
      have rep := observedFieldWorld base I v parsed p shake fits indexFits c outside s changed b role newFree
        (registeredWithHistory_exact base I v parsed req source p pk nonce shake wallet tape reply reads _ b seen)
      rw [seen] at spec
      change fieldMatch base p fits check a role (some b) = predicate
      apply Bool.eq_iff_iff.mpr
      simpa only [fieldMatch,Option.any_some,roots,decide_true,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,
        score,parsedRoot,Option.map_some,Option.getD_some,rep,original,msg,eq_self,true_and] using spec.symm
    · by_cases test : predicate = true
      · right
        have singleton : firstPassing (roleTest rem F score parsedRoot w r) (fun _ : Fin 1 => word) = some word := by
          simp [firstPassing,List.ofFn_succ,show roleTest rem F score parsedRoot w r word = true from test]
        have site := role_partner_site indexFits rem F score parsedRoot w r (fun _ : Fin 1 => word) word singleton
        change firstAddress table (roleInput r (parsedRoot (F w))) dst =
          firstAddress (sha rem (fieldWorld rem w (parsedRoot (F w)) r word))
            (roleInput r (parsedRoot (F (fieldWorld rem w (parsedRoot (F w)) r word)))) dst at site
        rw [center] at site
        change cut = firstAddress (sha rem changed) (roleInput r (parsedRoot (F changed))) dst at site
        rw [seen] at site
        have addr' := fillWorld_firstAddress indexFits c outside s changed (roleInput r b.binding) dst known
        have actual := addr.trans (site.trans addr'.symm)
        change firstAddress (fillSHA c table) msg dst =
            firstAddress (fillSHA c (sha rem changed)) (roleInput r b.binding) dst at actual
        rw [move,fillSHA_update c table cut word free,← addr] at actual
        exact ⟨b,rfl,(same_site_root_or_collision (fillSHA c table) r a.binding b.binding word actual).resolve_left (Ne.symm roots)⟩
      · left
        change fieldMatch base p fits check a role (some b) = predicate
        simp [fieldMatch,roots,Bool.eq_false_iff.mpr test]

end DeviceBinding.AnonymousEnrollment.Search
