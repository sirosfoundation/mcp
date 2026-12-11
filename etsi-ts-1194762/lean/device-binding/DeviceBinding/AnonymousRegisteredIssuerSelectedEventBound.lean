-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEventBound
import DeviceBinding.AnonymousRegisteredKeyedSelectedReportRun

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- A terminal public SHA check does not alter the earlier result when its
answer and updated cache are discarded. -/
theorem tableRun_discardSuffix {A B : Type} (P : OracleComp Raw A)
    (next : A → OracleComp Raw B) (initial : SharedShaXmd.Cache) :
    Prod.fst <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (P >>= fun a => (fun b => (a,b)) <$> next a) initial =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial := by
  change Prod.fst <$> (Prod.fst <$> runPublic
    (P >>= fun a => (fun b => (a,b)) <$> next a) initial) =ᵈ
      Prod.fst <$> runPublic P initial
  simp only [rawRun_bind, map_bind]
  conv_rhs => rw [map_eq_bind_pure_comp]
  apply EvalDistEq.bind_right
  rintro ⟨a,cache⟩
  rw [rawRun_map]
  simpa only [Signing.Table.run,runPublic,Functor.map_map,Function.comp_def,
    map_eq_bind_pure_comp,bind_assoc,pure_bind] using
    (OracleComp.EvalDistEq.bind_const (runPublic (next a) cache) (pure a : ProbComp A))

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- Erasing all T1/T2/T3 flags from the keyed selected-report experiment
recovers the exact native keyed evidence run. -/
theorem registeredEvidenceKeyedSelectedReportRun_evidence
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) :
    Prod.fst <$> registeredEvidenceKeyedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid check S T U V =ᵈ
    registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
      p S T U V := by
  unfold registeredEvidenceKeyedSelectedReportRun registeredEvidenceKeyedRun
  simp only [map_bind]
  apply EvalDistEq.bind_right
  intro keys
  change Prod.fst <$> (Prod.fst <$> runPublic _ (fun _ => none)) =ᵈ
    Prod.fst <$> runPublic _ (fun _ => none)
  simp only [rawRun_bind,map_bind,Functor.map_map]
  apply EvalDistEq.bind_right
  intro st
  rcases st with ⟨⟨⟨⟨prepared,reads⟩,sh⟩,logs⟩,cache⟩
  cases prepared with
  | none => simp [registeredEvidenceKeyedSelectedReportAfter,registeredEvidenceAfterKeyed,
      Signing.Table.run,runPublic]
  | some item =>
    rcases item with ⟨⟨k,ctx⟩,n⟩
    let P := registeredSearchReport base
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V sh logs) p S T U V reads
    let next := fun (z : List Row × Bool × Bool) => checkSelectedComparisons
      (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
        p valid S T U V check (registeredEvidence base I schema p ctx n reads z.1))
    let f := fun rows => (registeredEvidence base I schema p ctx n reads rows).map (Prod.mk k)
    have discard := (tableRun_discardSuffix P next cache).map
      (fun z => f z.1)
    have report := (registeredSearchReport_rows base
      (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V sh logs) p S T U V reads cache).map f
    have report' : (fun z => f z.1) <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        P cache =ᵈ f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n) S T U V sh logs) cache := by
      simpa only [P,Functor.map_map,Function.comp_def] using report
    have law := discard.trans report'
    simpa only [P,next,f,registeredEvidenceKeyedSelectedReportAfter,
      registeredEvidenceAfterKeyed,Signing.Table.run,runPublic,simulateQ_map,
      StateT.run_map,Functor.map_map,Function.comp_def] using law


/-- Erasing sampled H and all three report flags from the extended selected
report gives the actual keyed registered evidence distribution. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_keyedEvidence
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => Option.map Prod.snd z.1) <$>
      registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema choose
        pre wallet encode p valid checkRun S T U V fitI =ᵈ
      registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  have trace := (registeredEvidenceAnnotatedSelectedReportRun_project base I v parsed req
    source schema choose pre wallet encode p valid checkRun S T U V fitI).map Prod.fst
  have keyed := registeredEvidenceKeyedSelectedReportRun_evidence base I v parsed req source
    schema choose pre wallet encode p valid checkRun S T U V
  simpa only [Functor.map_map,Function.comp_def] using trace.trans keyed

/-- T4 on the full sampled-H T1/T2/T3 selected-report run is charged to
the concrete issuer forgery game. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_forge_le_adv
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (check : Obs → Bool)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      RegisteredIssuerForgeEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1)] ≤
    adv (forgeExp I v.core.sg
      (registeredIssuerForger base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_keyedEvidence base I v parsed
    req source schema choose pre wallet encode p valid checkRun S T U V fitI).prEvent_eq
    (RegisteredIssuerForgeEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law]
  exact registeredIssuerForgeEvent_le_adv base I v parsed req source schema choose pre wallet
    encode p S T U V valid check

/-- T5 on the full sampled-H T1/T2/T3 selected-report run is charged to
the concrete issuer key-exposure game. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_key_le_adv
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (check : Obs → Bool)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid checkRun S T U V fitI)}[
      RegisteredIssuerKeyEvent base I v schema p S T U V valid check
        (Option.map Prod.snd z.1)] ≤
    adv (keyExp I
      (registeredIssuerKeyer base I v parsed req source schema choose pre wallet encode
        p S T U V valid check)) := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_keyedEvidence base I v parsed
    req source schema choose pre wallet encode p valid checkRun S T U V fitI).prEvent_eq
    (RegisteredIssuerKeyEvent base I v schema p S T U V valid check)
  rw [prEvent_map] at law
  rw [law]
  exact registeredIssuerKeyEvent_le_adv base I v parsed req source schema choose pre wallet
    encode p S T U V valid check


end DeviceBinding.AnonymousEnrollment.Search
