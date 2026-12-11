-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativePicker
import DeviceBinding.AnonymousPhysicalTrialEquations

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

abbrev PhysicalPhaseCoins (n m S T U V : Nat) := PartnerCoins n m T U V × PhaseIndex n S T U V

noncomputable def phaseTable {n m S T U V : Nat} (cache : SharedShaXmd.Cache) (outside : ByteArray → BindingDigest)
    (words : Fin S → Prefix128) (x : PhysicalPhaseCoins n m S T U V) : ByteArray → BindingDigest :=
  let H := partnerSHA cache outside x.1
  H ∘ (phase words x.2).fixed H m

/-- This is the same actual raw-SHA client at every selected world. The
wallet's SHAKE responses are fixed at the actual pass-specific SHAKE table,
and all device signing replies are indexed by the physically returned SHA. -/
noncomputable def projectionProgram (shake : ByteArray → Prefix128) (wallet : OracleComp (WalletClient honest) ByteArray)
    (tape : TapeState) (tab : Key honest → Reply) :=
  registeredWithHistory base I v parsed req source p pk nonce shake (simulateQ (nativeAt shake) wallet) tape (tableReplies tab) reads

include indexFits in
/-- One tape witnesses the original, every SHAKE pass, and all fresh transfer,
field and BBS projections simultaneously over every possible finite world of
role cells and candidate vectors. Each center is the one actually in its row. -/
theorem physicalPhaseProjection (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (F : PhysicalPhaseCoins limbs base.transfer.reps S T U V → LayoutRow base × WalletLog honest) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    F ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake) ((phase words x.2).wallet P)))) →
    ∃ tape : TapeState, ∀ x : PartnerCoins limbs base.transfer.reps T U V,
      let ext := fillSHA cache outside
      let Fw := fun (t : SeedTable) (world : World limbs base.transfer.reps) =>
        worldFamily ext (projectionProgram base I v parsed req source p pk nonce reads shake client tape tab) t world
      let s := x.1
      let w := x.2.1
      let raw := originalPartnerTable cache outside x
      (∀ q, (F (x,q)).1.forkCenter = (F (x,q)).1.parsed.map fun o =>
        ⟨o.binding,tables (x,q) (bbsB0Address base.pedersen v o)⟩) ∧
      (F (x,.inl ())).1.parsed = Fw s w ∧
      (∀ root (i : Fin S), let patched := Function.update shake (ShakeProjection.address root) (words i)
        (F (x,.inr (.inl (root,i)))).1.parsed = worldFamily ext
          (projectionProgram base I v parsed req source p pk nonce reads patched client tape tab) s w) ∧
      (∀ root (j : Fin limbs) (i : Fin T), (∀ t : Fin base.transfer.reps, cache (transferAddress root j t) = none) →
        (F (x,.inr (.inr (.inl (root,j,i))))).1.parsed = Fw s (transferWorld w root j (x.2.2.1.1 i))) ∧
      (∀ root (r : Option SMRound) (i : Fin U), cache (firstAddress raw (roleInput r root) (roleDST r)) = none →
        (F (x,.inr (.inr (.inr (.inl (root,r,i)))))).1.parsed =
          Fw s (fieldWorld (bbsOutside ext s) w root r (x.2.2.1.2 i))) ∧
      (∀ d (i : Fin V), cache (blockKey d.val 1 bbsTag) = none →
        (F (x,.inr (.inr (.inr (.inr (d,i)))))).1.parsed = Fw (Function.update s d (x.2.2.2 i)) w) := by
  intro cache tables P hf
  obtain ⟨tape,law⟩ := registeredFamily_parsed base I v parsed req source tables shake
    (fun x => phase words x.2) tab p pk nonce client F hf
  refine ⟨tape,fun x => ?_⟩
  intro ext Fw s w raw
  have observed (q : PhaseIndex limbs S T U V) (sh : ByteArray → Prefix128)
      (shOK : (phase words q).shakeAt shake = sh) (world : World limbs base.transfer.reps) (seeds : SeedTable)
      (tablesOK : tables (x,q) = fillSHA cache (sha (bbsOutside ext seeds) world)) :
      (F (x,q)).1.parsed = worldFamily ext (projectionProgram base I v parsed req source p pk nonce reads sh client tape tab) seeds world := by
    have read := (law (x,q)).2
    dsimp only at read
    rw [shOK,tablesOK] at read
    change _ = runAt (withPrefix cache _) (sha (bbsOutside ext seeds) world)
    rw [withPrefix_run]
    exact read
  refine ⟨fun q => ?_,observed (.inl ()) shake rfl w s (partnerSHA_original cache outside x),fun root i => ?_,
    fun root j i fresh => ?_,fun root r i fresh => ?_,fun d i fresh => ?_⟩
  · rw [(law (x,q)).1]
    rfl
  · exact observed _ _ rfl _ _ (partnerSHA_original cache outside x)
  · exact observed _ _ rfl _ _ (partnerSHA_transfer indexFits cache outside x root j i fresh)
  · exact observed _ _ rfl _ _ (partnerSHA_field indexFits cache outside x root r i fresh)
  · exact observed _ _ rfl _ _ (partnerSHA_bbs indexFits cache outside x d i fresh)

end DeviceBinding.AnonymousEnrollment.Search
