-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAnnotatedUnion
import DeviceBinding.AnonymousRegisteredSelectedAuditEncoded

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryTrials Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- The selected comparison flag read against one total ordinary SHA table. -/
noncomputable def selectedAuditAt (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → Obs → Bool) (H : ByteArray → BindingDigest) (e : Option E) : Bool :=
  fieldB0Hit H ((registeredComparisonList base I v parsed schema (fun n => (encode n).val)
    p valid S T U V check e).map (fun q => q.inputs H))

private theorem registeredSearchReport_fixed_public (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) (H : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed H) (registeredSearchReport base P p S T U V reads) =
      (fun rows => (rows,
        fixedPriorScore p limbs base.transfer.reps reads (H ∘ replayAddress 0)
          (rows.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit (H ∘ replayAddress 0) (registeredFieldB0Pairs base p S T U V rows))) <$>
      simulateQ (Signing.Table.fixed H) P := by
  simp only [registeredSearchReport,registeredFieldB0Report,simulateQ_bind,simulateQ_map,
    readFieldB0Pairs_fixed,registeredPriorPinProbe_fixed,map_pure,bind_pure_comp,Functor.map_map,id_eq]

private theorem registeredRawRows_range_selected (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (pk : I.PK) (nonce : ByteArray)
    (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (shake : LocalShakeCache) (logs : Logs honest) :
    IsQueryBoundP (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs)
      (ReplayTable.outsideImage (basePoolEmbedding base.transfer.reps T U V)) 0 := by
  apply isQueryBoundP_bind (n := 0) (m := 0)
  · rw [liftComp_eq_liftM]
    apply IsQueryBoundP.of_imp _ (isQueryBoundP_liftM_isRight _)
    rintro (_ | _) bad
    · exact False.elim bad
    · rfl
  · intro words _
    rw [isQueryBoundP_map_iff]
    exact registeredRows_addressRange base I v parsed req source keys p pk nonce client words shake logs

omit [SampleableType Nonce] in
/-- The finite exterior covers the complete report plus selected-check raw
program. In particular H is sampled at all selected comparison addresses. -/
theorem annotatedRows_withBothReportsAndSelected
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool)
    (ctx : Ctx) (n : Nonce) (S T U V : Nat)
    (reads : List PrefixHashRead) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : Cache) (fitI : limbs*base.transfer.reps ≤ 65536)
    (agree : ∀ q, initial (replayAddress 0 q) = PrefixHashRead.shaAt q reads)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none) :
    ∃ ks : Finset ByteArray,
      ((fun z => ((z.2,
        fixedPriorScore p limbs base.transfer.reps reads z.1
          (z.2.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2)),
        selectedAuditAt base I v parsed schema encode p valid S T U V check z.1
          (registeredEvidence base I schema p ctx n reads z.2))) <$>
        annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val reads ks keys
          (wallet ctx.walletState n) shake logs S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base
          (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n) S T U V shake logs) p S T U V reads >>= fun z =>
          (fun hit => (z,hit)) <$> checkSelectedComparisons
            (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
              p valid S T U V check (registeredEvidence base I schema p ctx n reads z.1))) initial := by
  let P := registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
    (wallet ctx.walletState n) S T U V shake logs
  let R := registeredSearchReport base P p S T U V reads >>= fun z =>
    (fun hit => (z,hit)) <$> checkSelectedComparisons
      (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
        p valid S T U V check (registeredEvidence base I schema p ctx n reads z.1))
  let e := basePoolEmbedding base.transfer.reps T U V
  have fieldRange : IsQueryBoundP (registeredFieldB0Report base P id p S T U V)
      (ReplayTable.outsideImage e) 0 := by
    refine isQueryBoundP_bind (m := 0) (registeredRawRows_range_selected base I v parsed req source
      keys p ctx.issuerKey (encode n).val (wallet ctx.walletState n) S T U V shake logs)
      (fun rows _ => ?_)
    rw [isQueryBoundP_map_iff]
    exact readFieldB0Pairs_range _
  have reportRange : IsQueryBoundP (registeredSearchReport base P p S T U V reads)
      (ReplayTable.outsideImage e) 0 := by
    refine isQueryBoundP_bind (m := 0) fieldRange (fun z _ => ?_)
    exact isQueryBoundP_bind (m := 0)
      (registeredPriorPinProbe_addressRange base p reads z.1 T U V)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  have covered : IsQueryBoundP R (ReplayTable.outsideImage e) 0 := by
    dsimp only [R]
    refine isQueryBoundP_bind (m := 0) reportRange ?_
    intro z _
    rw [isQueryBoundP_map_iff]
    exact checkSelectedComparisons_range _
  obtain ⟨ks,law⟩ := physicalClient_mixture fitI initial (fun q => PrefixHashRead.shaAt q reads)
    R covered agree fresh
  refine ⟨ks, EvalDistEq.trans ?_ law⟩
  simp only [annotatedRows,map_bind,bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [R,registeredSearchReport_fixed_public,P,registeredRawRows,
    simulateQ_bind,Signing.simulateQ_fixed_liftCoins,simulateQ_map,
    checkSelectedComparisons_fixed,MultiUser.DigestSigning.fixedRun,
    Functor.map_map,Function.comp_def,selectedAuditAt]
  have original :
      (fun q => partnerSHA (fun k => PrefixHashRead.shaAt k reads)
        (fun k => if h : k ∈ ks then ext ⟨k,h⟩ else 0) x (replayAddress 0 q)) =
      fillSHA (fun k => PrefixHashRead.shaAt k reads)
        (originalPartnerTable (fun k => PrefixHashRead.shaAt k reads)
          (fun k => if h : k ∈ ks then ext ⟨k,h⟩ else 0) x) :=
    partnerSHA_original _ _ x
  simp only [map_pure,bind_pure_comp,Functor.map_map,original]
  simp only [map_bind,Functor.map_map]
  exact EvalDistEq.rfl

end DeviceBinding.AnonymousEnrollment.Search
