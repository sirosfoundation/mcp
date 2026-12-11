-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchBbsPicker
import DeviceBinding.AnonymousSearchShakePicker
import DeviceBinding.AnonymousSearchPhysicalRows
import DeviceBinding.AnonymousRegisteredList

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

structure PickedRows (A : Type) (p : Profile) (n S T U V : Nat) where
  original : A
  shake : Option (Fin S × A)
  transfer : Fin n → Option (Fin T × A)
  field : Option (PARoles p) → Option (Fin U × A)
  bbs : Option (Fin V × A)

/-- A secret-free postprocessor for the actual newest-first registered
schedule. The original, accepted center, seed, and every candidate are
read from these very rows; it returns whole selected rows and physical logs. -/
def pickRegistered (S T U V : Nat) (rows : List (LayoutRow base × WalletLog honest)) :
    Option (PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V) := do
  let original ← rows.getLast?
  let c ← rowCenter base original
  let a ← original.1.parsed
  let project := fun z : LayoutRow base × WalletLog honest => z.1.parsed
  let recorded := fun z : LayoutRow base × WalletLog honest => z.1.forkCenter
  pure ⟨original,nativeShake (T := T) (U := U) (V := V) base p fits check c a project rows,
    fun j => nativeTransfer (S := S) (U := U) (V := V) base p fits check c a j project rows,
    fun r => nativeField (S := S) (T := T) (V := V) base p fits check c a r project rows,
    nativeBbs (S := S) (T := T) (U := U) base p check c a project recorded rows⟩

private theorem scoreCenter (row : LayoutRow base × WalletLog honest) (c : Center)
    (accepted : rowCenter base row = some c) : row.1.forkCenter = some c := by
  unfold rowCenter at accepted
  cases h : row.1.original.accepted with
  | none => simp [h] at accepted
  | some _ => simpa [h] using accepted

/-- Keep each actual public phase's returned row in the comparison. The
search tests themselves use the common frozen raw-SHA client and its sampled
world and candidate vectors. -/
noncomputable def predictedRows (c : Center) (x : PartnerCoins limbs base.transfer.reps T U V)
    (client : OracleComp (WalletClient honest) ByteArray) (tab : Key honest → Reply) (tape : TapeState)
    (words : Fin S → Prefix128) (report : PhaseIndex limbs S T U V → LayoutRow base × WalletLog honest) :
    PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V :=
  let cache := fun k => PrefixHashRead.shaAt k reads
  let ext := fillSHA cache outside
  let rem := bbsOutside ext x.1
  let rb := sha ext x.2.1
  let raw := projectionProgram base I v parsed req source p pk nonce reads shake client tape tab
  let F := worldFamily ext raw x.1
  let score := fun z : Option Obs => z.any check
  let fB := fun t => worldFamily ext raw t x.2.1
  let seed := fun z : Option Obs =>
    rb (b0Key ((z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty) bbsTag)
  let phaseS := fun i : Fin S => (.inr (.inl (c.binding,i)) : Ix)
  let phaseT := fun (j : Fin limbs) (i : Fin T) => (.inr (.inr (.inl (c.binding,j,i))) : Ix)
  let phaseF := fun (role : Option (PARoles p)) (i : Fin U) => (.inr (.inr (.inr (.inl (c.binding,role.map (scheduledRound p),i)))) : Ix)
  let phaseB := fun i : Fin V => (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : Ix)
  ⟨report (.inl ()),
    (firstPassing (fun i => decide (words i ≠ shake (ShakeProjection.address c.binding)) &&
      score (report (phaseS i)).1.parsed && decide (parsedRoot (report (phaseS i)).1.parsed = c.binding)) id).map
      (fun i => (i,report (phaseS i))),
    fun j => (firstPassing (fun i => transferTest fits F score parsedRoot x.2.1 j (x.2.2.1.1 i)) id).map
      (fun i => (i,report (phaseT j i))),
    fun r => (firstPassing (fun i => roleTest rem F score parsedRoot x.2.1 (r.map (scheduledRound p)) (x.2.2.1.2 i)) id).map
      (fun i => (i,report (phaseF r i))),
    (firstPassing (fun i => partnerTest fB score seed (bbsProject rb) x.1 (x.2.2.2 i)) id).map
      (fun i => (i,report (phaseB i)))⟩

/-- A collision is tied to two registered observations at one specific
actual scheduled XMD trial. Both preimage evaluations use the original SHA. -/
def scheduledFieldCollision (p : Profile) (table : ByteArray → BindingDigest) (c : Center) (a : Obs)
    (report : PhaseIndex limbs S T U V → LayoutRow base × WalletLog honest) : Prop :=
  ∃ (r : Option (PARoles p)) (i : Fin U) (b : Obs),
    let role := r.map (scheduledRound p)
    (report (.inr (.inr (.inr (.inl (c.binding,role,i)))))).1.parsed = some b ∧
      collideAt table (b0Key (roleInput role a.binding) (roleDST role)) (b0Key (roleInput role b.binding) (roleDST role))

include indexFits in
/-- Simultaneous all-role earliest-index agreement on the actual native
registered eager family, with one common tape across all worlds. The BBS
and SHAKE tests agree exactly, even if some proposed words repeat. -/
theorem registeredPicks_agree (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → LayoutRow base × WalletLog honest) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake) ((phase words x.2).wallet P)))) →
    ∃ tape : TapeState,
      (∀ x : PartnerCoins limbs base.transfer.reps T U V, (family (x,.inl ())).1.parsed =
        worldFamily (fillSHA cache outside)
          (projectionProgram base I v parsed req source p pk nonce reads shake client tape tab) x.1 x.2.1) ∧
      ∀ (x : PartnerCoins limbs base.transfer.reps T U V) (c : Center) (a : Obs),
      let report := fun j => family (x,j)
      let table := fillSHA cache (originalPartnerTable cache outside x)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []
      rowCenter base (report (.inl ())) = some c → (report (.inl ())).1.parsed = some a →
      (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) →
      (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
        cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) →
      cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
      pickRegistered base p fits check S T U V rows =
        some (predictedRows base I v parsed req source p pk nonce shake reads fits outside check c x client tab tape words report) ∨
      scheduledFieldCollision base p table c a report := by
  intro cache tables P hf
  obtain ⟨tape,law⟩ := physicalPhaseProjection base I v parsed req source p pk nonce shake reads indexFits outside words tab client family hf
  refine ⟨tape, fun x => (law x).2.1, fun x c a => ?_⟩
  intro report table rows accepted actual freshT freshF freshB
  let ext := fillSHA cache outside
  let rb := sha ext x.2.1
  let raw (sh) := projectionProgram base I v parsed req source p pk nonce reads sh client tape tab
  let rem := bbsOutside ext x.1
  let Fw := fun (s : SeedTable) (w : World limbs base.transfer.reps) => worldFamily ext (raw shake) s w
  let F := Fw x.1
  let score := fun z : Option Obs => z.any check
  let project := fun z : LayoutRow base × WalletLog honest => z.1.parsed
  let recSeed := fun z : LayoutRow base × WalletLog honest => z.1.forkCenter
  let sel := rowCenter base (honest := honest)
  let org := report (.inl ())
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let seed := fun z => rb (b0Key (payload z) bbsTag)
  obtain ⟨seeds,orig,shakeWorld,trWorld,fieldWorlds,bbsWorld⟩ := law x
  have asParsed : F x.2.1 = some a := orig.symm.trans actual
  have old := seeds (.inl ())
  change org.1.forkCenter = org.1.parsed.map _ at old
  rw [scoreCenter base org c accepted,show org.1.parsed = some a from actual] at old
  have centerEq := Option.some.inj old
  have bindRoot : c.binding = a.binding := congrArg Center.binding centerEq
  have sameSeed : c.bbsSeed = seed (some a) := by
    have d := congrArg Center.bbsSeed centerEq
    change c.bbsSeed = tables (x,.inl ()) (bbsB0Address base.pedersen v a) at d
    rw [show tables (x,.inl ()) = table from partnerSHA_original cache outside x] at d
    exact d.trans (effectiveBbsSeed base indexFits outside x.1 x.2.1 cache _)
  have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
    rw [choices_length]
    unfold passCount
    cases p <;> simp <;> omega
  have last : rows.getLast? = some org := by
    change (evalCollect report _ _ _ _).getLast? = _
    rw [registeredHistory_of_center p report sel c accepted]
    simp [org]
  have substRow (sh : ByteArray → Prefix128) (b : Obs)
      (hit : worldFamily ext (raw sh) x.1 x.2.1 = some b) :
      b = fixedObservation (profile := p) base.pedersen v table sh parsed b.output :=
    registeredWithHistory_exact base I v parsed req source p pk nonce sh (simulateQ (nativeAt sh) client)
      tape (tableReplies tab) reads _ b hit
  have shakePick := nativeShake_index base I v parsed p shake fits check report project sel c a table words accepted
    bindRoot.symm (substRow _ a asParsed) (fun i b h => substRow _ b ((shakeWorld c.binding i).symm.trans h))
  have transferPick (j : Fin limbs) := nativeTransfer_index base I v parsed req source p pk nonce shake
    (simulateQ (nativeAt shake) client) tape (tableReplies tab) reads fits indexFits outside check x.1 x.2.1 x.2.2.1
    report project sel c a j accepted bindRoot asParsed (bindRoot ▸ freshT j) (fun i => trWorld _ j i (freshT j))
  classical
  by_cases collision : scheduledFieldCollision base p table c a report
  · exact Or.inr collision
  left
  have fieldPick (r : Option (PARoles p)) := by
    let k := r.map (scheduledRound p)
    have tag : roleDST k ∈ publicXmdTags := by
      cases k <;> apply List.mem_append_right <;> apply List.mem_map.mpr <;> exact ⟨_,List.mem_finRange _,rfl⟩
    have equal := fillWorld_firstAddress indexFits cache outside x.1 x.2.1 (roleInput k c.binding) _ tag
    have clean : cache (firstAddress (originalPartnerTable cache outside x) (roleInput k c.binding) (roleDST k)) = none :=
      (congrArg cache equal).symm.trans (freshF r)
    have picked := nativeField_index base I v parsed req source p pk nonce shake
      (simulateQ (nativeAt shake) client) tape (tableReplies tab) reads fits indexFits outside check x.1 x.2.1 x.2.2.1
      report project sel c a r accepted bindRoot asParsed (bindRoot ▸ freshF r) (fun i => fieldWorlds _ k i clean)
    exact picked.resolve_right (fun ⟨i,b,hit,coll⟩ => collision ⟨r,i,b,hit,coll⟩)
  have bbsPick := nativeBbs_index base I v parsed req source p pk nonce shake
    (simulateQ (nativeAt shake) client) tape (tableReplies tab) reads indexFits outside check x.1 x.2.1
    report project recSeed sel c a x.2.2.2 accepted asParsed sameSeed freshB (fun i => bbsWorld _ i freshB) (fun i => by
      let q := (.inr (.inr (.inr (.inr (c.bbsSeed,i)))) : Ix)
      have eq := seeds q
      change recSeed (report q) = (project (report q)).map _ at eq
      rw [eq]
      apply Option.map_congr
      intro b _
      apply congrArg (Center.mk b.binding)
      have tabEq := partnerSHA_bbs indexFits cache outside x c.bbsSeed i freshB
      exact (congrFun tabEq (bbsB0Address base.pedersen v b)).trans (effectiveBbsSeed base indexFits outside _ x.2.1 cache _))
  dsimp only at bbsPick shakePick
  unfold pickRegistered
  simp only [last, bind, Option.bind_some, show rowCenter base org = some c from accepted, show org.1.parsed = some a from actual, Option.pure_def, Option.some.injEq]
  change PickedRows.mk org _ _ _ _ = _
  unfold predictedRows
  congr 1
  · simpa only [size,rows,sel,project,recSeed,projectionProgram] using shakePick
  · funext j
    simpa only [size,rows,sel,project,recSeed,projectionProgram] using transferPick j
  · funext r
    simpa only [size,rows,sel,project,recSeed,projectionProgram] using fieldPick r
  · simpa only [size,rows,sel,project,recSeed,projectionProgram] using bbsPick
end DeviceBinding.AnonymousEnrollment.Search
