-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPrefixAggregate
import DeviceBinding.AnonymousRegisteredPriorAddressTransport

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L limbs N S T U V honest : Nat}
variable (base : BbsEphRequest limbs N L)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Report" => List Row × Bool × Bool

/-- Run the selected rows, then the field collision reads and the prior-pin
reads, all on the same ordinary SHA table. -/
noncomputable def registeredSearchReport (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) : OracleComp Raw Report := do
  let (rows,field) ← registeredFieldB0Report base P id p S T U V
  let pin ← registeredPriorPinProbe base p reads rows
  pure (rows,pin,field)

private theorem registeredSearchReport_fixed (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) (H : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed H) (registeredSearchReport base P p S T U V reads) =
      (fun rows => (rows,
        fixedPriorScore p limbs base.transfer.reps reads (H ∘ replayAddress 0)
          (rows.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit (H ∘ replayAddress 0) (registeredFieldB0Pairs base p S T U V rows))) <$>
      simulateQ (Signing.Table.fixed H) P := by
  simp only [registeredSearchReport, registeredFieldB0Report, simulateQ_bind, simulateQ_map,
    readFieldB0Pairs_fixed, registeredPriorPinProbe_fixed, map_pure, bind_pure_comp, Functor.map_map, id_eq]

private theorem table_run_map {A B : Type} (P : OracleComp Raw A) (f : A → B) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (f <$> P) initial =
      f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial := by
  simp only [Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map]

/-- Erasing the prior flag recovers the field report with an identical
field-probe budget. The erased reads take place only after the field flag. -/
theorem registeredSearchReport_field (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) (initial : Cache) :
    (fun z => (z.1,z.2.2)) <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base P p S T U V reads) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (registeredFieldB0Report base P id p S T U V) initial := by
  rw [← table_run_map]
  apply rawRun_law
  intro H
  simp only [simulateQ_map, registeredSearchReport_fixed, registeredFieldB0Report, simulateQ_bind,
    readFieldB0Pairs_fixed, map_pure, bind_pure_comp, Functor.map_map, Function.comp_def, id_eq]
  exact EvalDistEq.rfl

/-- The prior flag has the same law when the field comparisons are erased.
This uses equality on one fixed SHA table and the ordinary lazy-table law. -/
theorem registeredSearchReport_prior (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) (initial : Cache) :
    (fun z => z.2.1) <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base P p S T U V reads) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (P >>= registeredPriorPinProbe base p reads) initial := by
  rw [← table_run_map]
  apply rawRun_law
  intro H
  simp only [simulateQ_map, registeredSearchReport_fixed, simulateQ_bind, registeredPriorPinProbe_fixed,
    bind_pure_comp, Functor.map_map, Function.comp_def]
  exact EvalDistEq.rfl

theorem registeredSearchReport_rows (P : OracleComp Raw (List Row)) (p : Profile)
    (S T U V : Nat) (reads : List PrefixHashRead) (initial : Cache) :
    Prod.fst <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base P p S T U V reads) initial =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial := by
  have law := (registeredSearchReport_field base P p S T U V reads initial).map Prod.fst
  refine EvalDistEq.trans ?_ (registeredFieldB0Report_erases base p P id initial S T U V)
  simpa only [Functor.map_map, Function.comp_def] using law

variable (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

private theorem registeredRawRows_range (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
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

/-- The exterior is chosen for the program that actually returns both flags,
so its support includes the prior B0 reads even with no parsed field trials. -/
theorem annotatedRows_withBothReports (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (reads : List PrefixHashRead) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : Cache) (fitI : limbs*base.transfer.reps ≤ 65536)
    (agree : ∀ k, initial (replayAddress 0 k) = PrefixHashRead.shaAt k reads)
    (fresh : ∀ i : PoolIndex base.transfer.reps T U V, initial (poolByte i) = none) :
    ∃ ks : Finset ByteArray,
      ((fun z => (z.2,
        fixedPriorScore p limbs base.transfer.reps reads z.1 (z.2.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2))) <$>
        annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (registeredSearchReport base
        (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) p S T U V reads) initial := by
  let P := registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs
  let e := basePoolEmbedding base.transfer.reps T U V
  have fieldRange : IsQueryBoundP (registeredFieldB0Report base P id p S T U V) (ReplayTable.outsideImage e) 0 := by
    refine isQueryBoundP_bind (m := 0) (registeredRawRows_range base I v parsed req source keys p pk nonce
      client S T U V shake logs) (fun rows _ => ?_)
    rw [isQueryBoundP_map_iff]
    exact readFieldB0Pairs_range _
  have covered : IsQueryBoundP (registeredSearchReport base P p S T U V reads) (ReplayTable.outsideImage e) 0 := by
    refine isQueryBoundP_bind (m := 0) fieldRange (fun z _ => ?_)
    exact isQueryBoundP_bind (m := 0) (registeredPriorPinProbe_addressRange base p reads z.1 T U V)
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  obtain ⟨ks,law⟩ := physicalClient_mixture fitI initial (fun k => PrefixHashRead.shaAt k reads) _ covered agree fresh
  refine ⟨ks, EvalDistEq.trans ?_ law⟩
  simp only [annotatedRows, map_bind, bind_assoc]
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro x
  simp only [registeredSearchReport_fixed, P, registeredRawRows, simulateQ_bind,
    Signing.simulateQ_fixed_liftCoins, simulateQ_map, map_bind,
    MultiUser.DigestSigning.fixedRun, Functor.map_map, Function.comp_def]
  have original :
      (fun k => partnerSHA (fun m => PrefixHashRead.shaAt m reads)
        (fun m => if h : m ∈ ks then ext ⟨m,h⟩ else 0) x (replayAddress 0 k)) =
        fillSHA (fun m => PrefixHashRead.shaAt m reads)
          (originalPartnerTable (fun m => PrefixHashRead.shaAt m reads)
            (fun m => if h : m ∈ ks then ext ⟨m,h⟩ else 0) x) :=
    partnerSHA_original _ _ x
  simp only [map_pure, bind_pure_comp, Functor.map_map, original]
  exact EvalDistEq.rfl

noncomputable def registeredSearchSamplingLoss (p : Profile) (qWallet qRead qShake ht hx hb hs S T U V : Nat) : ENNReal :=
  (((qShake+1) * (1+hs) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
    searchTail (Fintype.card Prefix128) hs S +
    (deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead)
      (Fintype.card (PARoles p)) ht hx T U + bbsAllowance (qWallet+qRead) hb V)

/-- The eligible search loss and the two measurable flags cover the actual
physical search miss at each reached registered prefix. -/
theorem registeredSearchReport_miss (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (fits : base.transfer.bc ≤ 256) (check : Obs → Bool)
    (pk : I.PK) (nonce : ByteArray) (client : OracleComp (WalletClient honest) ByteArray)
    (S T U V : Nat) (reads : List PrefixHashRead) (shake : LocalShakeCache) (logs : Logs honest)
    (initial : Cache) (fitI : limbs*base.transfer.reps ≤ 65536)
    (agrees : PrefixCacheAgrees reads initial shake) (qWallet qRead qShake ht hx hb hs : Nat)
    (hw : ∀ sh, IsQueryBoundP (simulateQ (nativeAt sh) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead)
    (hshake : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake qShake) :
    let draw := Signing.Table.run (fun _ => $ᵗ BindingDigest) (registeredSearchReport base
      (registeredRawRows base I v parsed req source keys p pk nonce client S T U V shake logs) p S T U V reads) initial
    Pr{let z ← draw}[rowsSearchMiss base p fits check z.1 S T U V] ≤
      registeredSearchSamplingLoss base p qWallet qRead qShake ht hx hb hs S T U V +
      Pr{let z ← draw}[z.2.1 = true] + Pr{let z ← draw}[z.2.2 = true] := by
  intro draw
  obtain ⟨ks,law⟩ := annotatedRows_withBothReports base I v parsed req source keys p pk nonce client S T U V
    reads shake logs initial fitI agrees.base agrees.pool
  rw [← law.prEvent_eq (fun z => rowsSearchMiss base p fits check z.1 S T U V),prEvent_map,
    ← law.prEvent_eq (fun z => z.2.1 = true),prEvent_map,← law.prEvent_eq (fun z => z.2.2 = true),prEvent_map]
  let P := annotatedRows base I v parsed req source p pk nonce reads ks keys client shake logs S T U V
  let cache := fun k => PrefixHashRead.shaAt k reads
  let prior := shake ∘ ShakeProjection.address
  let eligible := fun z : (ByteArray → BindingDigest) × List Row =>
    rowsShakeLoss base p fits check prior z.2 S T U V ∨ rowsAuxLoss base fits check p cache z.1 z.2 S T U V
  let pin := fun z : (ByteArray → BindingDigest) × List Row =>
    fixedPriorScore p limbs base.transfer.reps reads z.1 (z.2.getLast?.bind (fun row => row.1.forkCenter)) = true
  let field := fun z : (ByteArray → BindingDigest) × List Row =>
    fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2) = true
  refine (prEvent_mono P _ (fun z => (eligible z ∨ pin z) ∨ field z) ?_).trans
    ((prEvent_or_le P (fun z => eligible z ∨ pin z) field).trans (add_le_add ?_ le_rfl))
  · intro z miss
    rcases rowsSearchMiss_split base p fits check prior cache z.1 z.2 miss with good | exc
    · exact .inl (.inl good)
    · rcases exception_prior_or_field base p check prior cache z.1 z.2 exc with before | collision
      · obtain ⟨org,c,a,old,center,_,_,hp⟩ := before
        refine .inl (.inr (nativePriorPin_oldest_detected base p reads z.1 z.2 org c old center ?_))
        simpa only [prior, Function.comp_apply, agrees.shake, RegisteredPriorAddressPin,
          PrefixHashRead.shakeRootAt, PrefixHashRead.bbsFirstAt] using hp
      · exact .inr collision
  · exact (prEvent_or_le P eligible pin).trans (add_le_add
      (annotatedRows_eligible base I v parsed req source p fits check pk nonce reads keys client shake logs ks
        qWallet qRead qShake ht hx hb hs hw hr hshake fitI) le_rfl)

end DeviceBinding.AnonymousEnrollment.Search
