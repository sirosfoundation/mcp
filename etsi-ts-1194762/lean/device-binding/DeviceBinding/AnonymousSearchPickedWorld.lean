-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedEvidence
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

/-- Original admission returns exactly the public stored fork center. -/
theorem rowCenter_seed (org : Row) (c : Center) (hit : rowCenter base org = some c) :
    org.1.forkCenter = some c := by
  unfold rowCenter at hit
  cases h : org.1.original.accepted with
  | none => simp [h] at hit
  | some _ => simpa [h] using hit

include indexFits in
/-- Simultaneous readback of all actual first-passing physical rows in the
coupled replay. Both the candidate word and the native output of each
selected auxiliary row agree with the first passing common-world sibling,
and the physical oldest row/log is retained verbatim. -/
theorem supportedPickedEvidence (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (tables y) tab (simulateQ (nativeAt shake) ((phase words y.2).wallet P)))) →
    ∃ tape : TapeState, ∀ (x : PartnerCoins limbs base.transfer.reps T U V) (c : Center) (a : Obs),
      let report := fun j => family (x,j)
      let table := fillSHA cache (originalPartnerTable cache outside x)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 []
      let history := historyPartnersAt base I v parsed req source p pk nonce shake (simulateQ (nativeAt shake) client) tape (tableReplies tab)
        reads (scheduledRound p) fits outside check x.1 x.2.1 x.2.2.1 x.2.2.2
      rowCenter base (report (.inl ())) = some c → (report (.inl ())).1.parsed = some a →
      (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) →
      (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
        cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) →
      cache (blockKey c.bbsSeed.val 1 bbsTag) = none →
      (∃ z, pickRegistered base p fits check S T U V rows = some z ∧ z.original = report (.inl ()) ∧
        pickedPartners base p x z = history ∧
        z = predictedRows base I v parsed req source p pk nonce shake reads fits outside check c x client tab tape words report) ∨
      scheduledFieldCollision base p table c a report := by
  intro cache tables P hf
  obtain ⟨tape,orig,picks⟩ := registeredPicks_agree base I v parsed req source p pk nonce shake reads fits indexFits outside check words tab client family hf
  obtain ⟨physical,worlds⟩ := physicalPhaseProjection base I v parsed req source p pk nonce shake reads indexFits outside words tab client family hf
  let ext := fillSHA cache outside
  let W := fun (t : TapeState) (s : SeedTable) (w : World limbs base.transfer.reps) =>
    worldFamily ext (projectionProgram base I v parsed req source p pk nonce reads shake client t tab) s w
  refine ⟨tape,fun x c a => ?_⟩
  intro report table rows history accepted actual freshT freshF freshB
  rcases picks x c a accepted actual freshT freshF freshB with chosen | coll
  · left
    refine ⟨_,chosen,rfl,?_,rfl⟩
    have same (s : SeedTable) (w : World limbs base.transfer.reps) : W physical s w = W tape s w := by
      let y : PartnerCoins limbs base.transfer.reps T U V := (s,w,x.2.2)
      exact ((worlds y).2.1).symm.trans (orig y)
    obtain ⟨seeds,old,_,transfer,field,bbs⟩ := worlds x
    have selected := seeds (.inl ())
    change (report (.inl ())).1.forkCenter = (report (.inl ())).1.parsed.map _ at selected
    rw [rowCenter_seed base _ c accepted,actual] at selected
    have eq := Option.some.inj selected
    have center : c.binding = a.binding := congrArg Center.binding eq
    have rawSeed := congrArg Center.bbsSeed eq
    change c.bbsSeed = tables (x,.inl ()) (bbsB0Address base.pedersen v a) at rawSeed
    have b0 : c.bbsSeed = sha ext x.2.1 (bbsB0Address base.pedersen v a) := by
      rw [show tables (x,.inl ()) = table from partnerSHA_original cache outside x] at rawSeed
      exact rawSeed.trans (effectiveBbsSeed base indexFits outside x.1 x.2.1 cache _)
    have actualWorld : W tape x.1 x.2.1 = some a := (orig x).symm.trans actual
    apply projectedTrials base I v parsed req source p pk nonce shake reads fits outside check c x client tab tape words report
    · exact orig x
    · change c.binding = parsedRoot (W tape x.1 x.2.1)
      rw [actualWorld]
      exact center
    · change c.bbsSeed = sha ext x.2.1 (b0Key (((W tape x.1 x.2.1).map (fun o => bbsPayload base.pedersen v o.output)).getD ByteArray.empty) bbsTag)
      rw [actualWorld]
      exact b0
    · intro j i
      exact (transfer _ j i (freshT j)).trans (same _ _)
    · intro r i k
      have tag : roleDST k ∈ publicXmdTags := by
        cases k <;> apply List.mem_append_right <;> apply List.mem_map.mpr <;> exact ⟨_,List.mem_finRange _,rfl⟩
      have equal := fillWorld_firstAddress indexFits cache outside x.1 x.2.1 (roleInput k c.binding) _ tag
      have clean : cache (firstAddress (originalPartnerTable cache outside x) (roleInput k c.binding) (roleDST k)) = none :=
        (congrArg cache equal).symm.trans (freshF r)
      exact (field _ k i clean).trans (same _ _)
    · intro i
      exact (bbs _ i freshB).trans (same _ _)
  · exact Or.inr coll

end DeviceBinding.AnonymousEnrollment.Search
