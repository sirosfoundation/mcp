-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAllSites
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

/-- Record the actual proposed word alongside the parsed native result of
each chosen row. The public selector itself needs only its bounded index. -/
def pickedPartners (x : PartnerCoins limbs base.transfer.reps T U V) (z : PickedRows Row p limbs S T U V) :
    Partners (Option Obs) (PARoles p) limbs base.transfer.reps :=
  ⟨z.original.1.parsed,fun j => (z.transfer j).map fun hit => (x.2.2.1.1 hit.1,hit.2.1.parsed),
    fun r => (z.field r).map fun hit => (x.2.2.1.2 hit.1,hit.2.1.parsed),
    z.bbs.map fun hit => (x.2.2.2 hit.1,hit.2.1.parsed)⟩

/-- Only selected physical rows enter these recovery views. The logged
trial words and oracle tables are used solely to justify this projection. -/
def pickedViews (a b : Obs) (z : PickedRows Row p limbs S T U V) : SelectedViews Obs limbs (PARoles p) :=
  ⟨a,b,fun j => ((z.transfer j).bind fun hit => hit.2.1.parsed).getD a,
       fun r => ((z.field r).bind fun hit => hit.2.1.parsed).getD a⟩

theorem pickedPartnerViews (x : PartnerCoins limbs base.transfer.reps T U V) (a b : Obs) (z : PickedRows Row p limbs S T U V) :
    partnerViews a b (pickedPartners base p x z) = pickedViews base p a b z := by
  unfold partnerViews pickedPartners pickedViews
  simp only [Option.bind_map,Function.comp_def]

private theorem mappedTrial {N : Nat} {W A B : Type} (xs : Fin N → W) (test : W → Bool)
    (report : Fin N → A) (project : A → B) (out : W → B)
    (correct : ∀ i,project (report i) = out (xs i)) :
    ((firstPassing (fun i => test (xs i)) id).map (fun i => (i,report i))).map (fun h => (xs h.1,project h.2)) =
      (firstPassing test xs).map (fun w => (w,out w)) := by
  rw [← firstIndex_word xs test]
  simp only [Option.map_map,Function.comp_def,correct]

theorem projectedTrials (c : Center) (x : PartnerCoins limbs base.transfer.reps T U V)
    (client : OracleComp (WalletClient honest) ByteArray) (tab : Key honest → Reply) (tape : TapeState)
    (words : Fin S → Prefix128) (report : Ix → Row) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let ext := fillSHA cache outside
    let raw := projectionProgram base I v parsed req source p pk nonce reads shake client tape tab
    let family := fun s w => worldFamily ext raw (limbs := limbs) (reps := base.transfer.reps) s w
    let rem := bbsOutside ext x.1
    let rb := sha ext x.2.1
    let seed := fun (z : Option Obs) => rb (b0Key ((z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty) bbsTag)
    let orig := family x.1 x.2.1
    (report (.inl ())).1.parsed = orig → c.binding = parsedRoot orig → c.bbsSeed = seed orig →
    (∀ (j : Fin limbs) (i : Fin T),
      (report (.inr (.inr (.inl (c.binding,j,i))))).1.parsed = family x.1 (transferWorld x.2.1 c.binding j (x.2.2.1.1 i))) →
    (∀ (r : Option (PARoles p)) (i : Fin U), let k := r.map (scheduledRound p)
      (report (.inr (.inr (.inr (.inl (c.binding,k,i)))))).1.parsed =
        family x.1 (fieldWorld rem x.2.1 c.binding k (x.2.2.1.2 i))) →
    (∀ (i : Fin V), (report (.inr (.inr (.inr (.inr (c.bbsSeed,i)))))).1.parsed =
      family (Function.update x.1 c.bbsSeed (x.2.2.2 i)) x.2.1) →
    pickedPartners base p x (predictedRows base I v parsed req source p pk nonce shake reads fits outside check
      c x client tab tape words report) =
      historyPartnersAt base I v parsed req source p pk nonce shake (simulateQ (nativeAt shake) client) tape (tableReplies tab)
        reads (scheduledRound p) fits outside check x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  intro cache ext raw family rem rb seed orig old bindRoot sameSeed tr fi bb
  let project := fun z : Row => z.1.parsed
  let score := fun z : Option Obs => z.any check
  let trJob (j : Fin limbs) (i : Fin T) := report (.inr (.inr (.inl (c.binding,j,i))))
  let fiJob (r : Option (PARoles p)) (i : Fin U) := report (.inr (.inr (.inr (.inl (c.binding,r.map (scheduledRound p),i)))))
  let bbJob (i : Fin V) := report (.inr (.inr (.inr (.inr (c.bbsSeed,i)))))
  have oneT (j : Fin limbs) := mappedTrial x.2.2.1.1 (transferTest fits (family x.1) score parsedRoot x.2.1 j)
    (trJob j) project (fun w => family x.1 (transferWorld x.2.1 (parsedRoot orig) j w)) (fun i => (tr j i).trans (by rw [bindRoot]))
  have oneF (r : Option (PARoles p)) := mappedTrial x.2.2.1.2
    (roleTest rem (family x.1) score parsedRoot x.2.1 (r.map (scheduledRound p))) (fiJob r) project
    (fun w => family x.1 (fieldWorld rem x.2.1 (parsedRoot orig) (r.map (scheduledRound p)) w))
    (fun i => (fi r i).trans (by rw [bindRoot]))
  have oneB := mappedTrial x.2.2.2 (partnerTest (fun s => family s x.2.1) score seed (bbsProject rb) x.1)
    bbJob project (fun w => family (Function.update x.1 (seed orig) w) x.2.1) (fun i => (bb i).trans (by rw [sameSeed]))
  unfold pickedPartners predictedRows historyPartnersAt partnersAt
  dsimp only
  congr 1
  · exact funext oneT
  · funext r
    cases r with
    | none => exact oneF none
    | some r => exact oneF (some r)

end DeviceBinding.AnonymousEnrollment.Search
