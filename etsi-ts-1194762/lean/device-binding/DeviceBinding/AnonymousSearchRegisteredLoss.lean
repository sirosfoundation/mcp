-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRegisteredPicker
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

/-- A missing public transfer, field, or BBS return. The SHAKE stage has
its own word-search rate. -/
def PickedRows.auxMiss {A : Type} {p : Profile} {n S T U V : Nat} (z : PickedRows A p n S T U V) : Prop :=
  ((∃ j, z.transfer j = none) ∨ ∃ r, z.field r = none) ∨ z.bbs = none

private theorem indexMiss {W E D : Type} {K : Nat}
    (xs : Fin K → W) (f : W → Bool) (row : Fin K → E) (ret : W → D) :
    (firstPassing (fun i => f (xs i)) id).map row = none ↔ (firstPassing f xs).map ret = none := by
  rw [← firstIndex_word xs f]
  simp only [Option.map_eq_none_iff]

theorem predictedRows_auxMiss (c : Center) (x : PartnerCoins limbs base.transfer.reps T U V)
    (client : OracleComp (WalletClient honest) ByteArray) (tab : Key honest → Reply) (tape : TapeState)
    (words : Fin S → Prefix128) (report : Ix → LayoutRow base × WalletLog honest) :
    let ext := fillSHA (fun k => PrefixHashRead.shaAt k reads) outside
    let raw := projectionProgram base I v parsed req source p pk nonce reads shake client tape tab
    let score := fun z : Option Obs => z.any check
    let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
    (predictedRows base I v parsed req source p pk nonce shake reads fits outside check c x client tab tape words report).auxMiss ↔
      (partnersAt (scheduledRound p) fits ext raw score parsedRoot payload x.1 x.2.1 x.2.2.1 x.2.2.2).miss := by
  intro ext raw score payload
  unfold PickedRows.auxMiss Partners.miss Partners.deviceMiss
  apply or_congr
  · apply or_congr
    · apply exists_congr
      intro j
      exact indexMiss _ _ _ _
    · apply exists_congr
      intro r
      cases r with
      | none => exact indexMiss _ _ _ _
      | some r => exact indexMiss _ _ _ _
  · exact indexMiss _ _ _ _

include indexFits in
/-- The measured loss on a supported public family, after sampling the actual
shared transfer, field, and BBS words. A parsed eligible center and fresh
sites are inspected in the physical rows; the exception requires a particular
pair of observed XMD B0 preimages at a scheduled trial. -/
theorem registeredPicks_miss (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → LayoutRow base × WalletLog honest)
    (qWallet qRead ht hx hb : Nat)
    (hw : IsQueryBoundP (simulateQ (nativeAt shake) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake) ((phase words x.2).wallet P)))) →
    Pr{let x ← samplePartnerCoins limbs base.transfer.reps T U V}[
      let report := fun j => family (x,j)
      let table := fillSHA cache (originalPartnerTable cache outside x)
      let rows := evalCollect report (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []
      ∃ (c : Center) (a : Obs),
        rowCenter base (report (.inl ())) = some c ∧ (report (.inl ())).1.parsed = some a ∧ check a = true ∧
        (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) ∧
        (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
          cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) ∧
        cache (blockKey c.bbsSeed.val 1 bbsTag) = none ∧
        ¬ scheduledFieldCollision base p table c a report ∧
        (∀ z, pickRegistered base p fits check S T U V rows = some z → z.auxMiss)] ≤
      deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V := by
  classical
  intro cache tables P hf
  obtain ⟨tape,orig,picks⟩ := registeredPicks_agree base I v parsed req source p pk nonce shake reads fits indexFits outside check words tab client family hf
  let ext := fillSHA cache outside
  let raw := projectionProgram base I v parsed req source p pk nonce reads shake client tape tab
  let score := fun z : Option Obs => z.any check
  let payload := fun (z : Option Obs) => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
  let coins := samplePartnerCoins limbs base.transfer.reps T U V
  let records := fun (x : PartnerCoins limbs base.transfer.reps T U V) =>
    partnersAt (scheduledRound p) fits ext raw score parsedRoot payload x.1 x.2.1 x.2.2.1 x.2.2.2
  have eq : records <$> coins = commonPartners (scheduledRound p) fits ext raw score parsedRoot payload T U V := by
    simp only [records,coins,samplePartnerCoins,map_bind,map_pure,commonPartners]
  have bound := registeredWithHistory_miss base I v parsed req source p pk nonce shake (simulateQ (nativeAt shake) client)
    tape (tableReplies tab) reads fits indexFits ext check qWallet qRead ht hx hb T U V hw hr
  change Pr{let z ← commonPartners (scheduledRound p) fits ext raw score parsedRoot payload T U V}[score z.center = true ∧ z.miss] ≤ _ at bound
  rw [← eq,prEvent_map] at bound
  apply (prEvent_mono coins _ _ ?_).trans bound
  rintro x ⟨c,a,hc,ha,valid,freshT,freshF,freshB,clean,miss⟩
  have found := ((picks x c a hc ha freshT freshF freshB).resolve_right clean)
  refine ⟨?_,?_⟩
  · change (worldFamily ext raw x.1 x.2.1).any check = true
    rw [← orig x,ha]
    exact valid
  · apply (predictedRows_auxMiss base I v parsed req source p pk nonce shake reads fits outside check c x client tab tape words _).1
    exact miss _ found

end DeviceBinding.AnonymousEnrollment.Search
