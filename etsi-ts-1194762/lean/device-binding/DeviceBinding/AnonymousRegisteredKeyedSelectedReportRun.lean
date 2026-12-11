-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedReportMixture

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
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- The selected-audit raw suffix retains keyed evidence and all three
reports from the same registered rows and public SHA state. -/
noncomputable def registeredEvidenceKeyedSelectedReportAfter
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) (st : KStage) :
    OracleComp Raw (Option (I.K × E) × Bool × Bool × Bool) :=
  match st.1.1.1 with
  | none => pure (none,false,false,false)
  | some ((k,ctx),n) =>
    (fun z => ((registeredEvidence base I schema p ctx n st.1.1.2 z.1.1).map (Prod.mk k),
      z.1.2.1,z.1.2.2,z.2)) <$>
      (registeredSearchReport base
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.2 st.2) p S T U V st.1.1.2 >>= fun z =>
        (fun hit => (z,hit)) <$> checkSelectedComparisons
          (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
            p valid S T U V check (registeredEvidence base I schema p ctx n st.1.1.2 z.1)))

/-- At every reached keyed setup, one finite exterior covers the rows,
prior/field probes, and selected comparisons on the same sampled H. -/
theorem registeredKeyedStage_withSelectedReport
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (_prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ∃ ks : Finset ByteArray,
      ((fun z => ((z.2,
        fixedPriorScore p limbs base.transfer.reps st.1.1.1.2 z.1
          (z.2.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2)),
        selectedAuditAt base I v parsed schema encode p valid S T U V check z.1
          (registeredEvidence base I schema p ctx n st.1.1.1.2 z.2))) <$>
        annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val st.1.1.1.2
          ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base
          (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) p S T U V st.1.1.1.2 >>= fun z =>
          (fun hit => (z,hit)) <$> checkSelectedComparisons
            (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
              p valid S T U V check (registeredEvidence base I schema p ctx n st.1.1.1.2 z.1))) st.2 := by
  have live := registeredSearchSetupRawKeyed_live base I schema choose pre keys st seen
  exact annotatedRows_withBothReportsAndSelected base I v parsed req source schema wallet encode
    keys p valid check ctx n S T U V st.1.1.1.2 st.1.1.2 st.1.2 st.2 fitI
    (fun q => live.base q) (fun i => live.pool i)


/-- The selected-report suffix retains sampled H, keyed evidence, and all
three reports from one physical row draw. -/
noncomputable def registeredKeyedSelectedReportAnnotatedSuccess
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool) :=
  let ks : Finset ByteArray := Classical.choose (registeredKeyedStage_withSelectedReport base I
    v parsed req source schema choose pre wallet encode keys p valid check S T U V fitI st seen
    k ctx n prepared)
  (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.2).map
      (fun e => (z.1,(k,e))),
    fixedPriorScore p limbs base.transfer.reps st.1.1.1.2 z.1
      (z.2.getLast?.bind (fun row => row.1.forkCenter)),
    fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2),
    selectedAuditAt base I v parsed schema encode p valid S T U V check z.1
      (registeredEvidence base I schema p ctx n st.1.1.1.2 z.2))) <$>
    annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val st.1.1.1.2
      ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V

/-- Erasing sampled H recovers the raw keyed combined report on that same
reached setup and its already sampled lazy SHA state. -/
theorem registeredKeyedSelectedReportAnnotatedSuccess_project
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2.1,z.2.2.2)) <$>
      registeredKeyedSelectedReportAnnotatedSuccess base I v parsed req source schema choose pre
        wallet encode keys p valid check S T U V fitI st seen k ctx n prepared =ᵈ
    (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.1.1).map (Prod.mk k),
      z.1.2.1,z.1.2.2,z.2)) <$>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchReport base
          (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) p S T U V st.1.1.1.2 >>= fun z =>
          (fun hit => (z,hit)) <$> checkSelectedComparisons
            (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
              p valid S T U V check (registeredEvidence base I schema p ctx n st.1.1.1.2 z.1))) st.2 := by
  have law := Classical.choose_spec (registeredKeyedStage_withSelectedReport base I v parsed
    req source schema choose pre wallet encode keys p valid check S T U V fitI st seen k ctx n prepared)
  have mapped := law.map (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.1.1).map
    (Prod.mk k),z.1.2.1,z.1.2.2,z.2))
  simpa only [registeredKeyedSelectedReportAnnotatedSuccess,Functor.map_map,Option.map_map,
    Function.comp_def] using mapped


/-- A reached-prefix selected-report suffix retains sampled H and all three
reports, including exact registration-abort behavior. -/
noncomputable def registeredEvidenceAnnotatedSelectedReportSuffix
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool) :=
  match prepared : st.1.1.1.1 with
  | none => pure (none,false,false,false)
  | some ((k,ctx),n) =>
    registeredKeyedSelectedReportAnnotatedSuccess base I v parsed req source schema choose pre
      wallet encode keys p valid check S T U V fitI st seen k ctx n prepared

/-- Erasing sampled H recovers the raw keyed combined suffix. -/
theorem registeredEvidenceAnnotatedSelectedReportSuffix_project
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2.1,z.2.2.2)) <$>
      registeredEvidenceAnnotatedSelectedReportSuffix base I v parsed req source schema choose pre
        wallet encode keys p valid check S T U V fitI st seen =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
          keys p valid check S T U V st.1) st.2 := by
  unfold registeredEvidenceAnnotatedSelectedReportSuffix
  split
  · simp [registeredEvidenceKeyedSelectedReportAfter,Signing.Table.run, *]
  · rename_i k ctx n prepared
    have law := registeredKeyedSelectedReportAnnotatedSuccess_project base I v parsed req source
      schema choose pre wallet encode keys p valid check S T U V fitI st seen k ctx n prepared
    simpa [registeredEvidenceKeyedSelectedReportAfter,prepared,Signing.Table.run,runPublic,
      simulateQ_map,StateT.run_map,Functor.map_map,Function.comp_def] using law

/-- The measured keyed combined run retains issuer key and all three reports
on the actual raw setup and suffix. -/
noncomputable def registeredEvidenceKeyedSelectedReportRun
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) :
    ProbComp (Option (I.K × E) × Bool × Bool × Bool) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
        keys p valid check S T U V) (fun _ => none)

/-- The analytical full run retains sampled H, keyed evidence, and T1/T2/T3
flags from the same public table. -/
noncomputable def registeredEvidenceAnnotatedSelectedReportRun
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool) := do
  let keys ← sampleHonestKeys honest
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)
  let st ← setup
  if seen : st ∈ support setup then
    registeredEvidenceAnnotatedSelectedReportSuffix base I v parsed req source schema choose pre
      wallet encode keys p valid check S T U V fitI st seen
  else pure (none,false,false,false)

/-- Erasing sampled H yields the exact measured keyed combined run. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_project
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2.1,z.2.2.2)) <$>
      registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema choose pre
        wallet encode p valid check S T U V fitI =ᵈ
      registeredEvidenceKeyedSelectedReportRun base I v parsed req source schema choose pre
        wallet encode p valid check S T U V := by
  unfold registeredEvidenceAnnotatedSelectedReportRun registeredEvidenceKeyedSelectedReportRun
  simp only [map_bind]
  apply EvalDistEq.bind_right
  intro keys
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys)
    (fun _ => none)
  let traced := fun st : (KStage × Cache) =>
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2.1,z.2.2.2)) <$>
      (if seen : st ∈ support setup then
        registeredEvidenceAnnotatedSelectedReportSuffix base I v parsed req source schema choose pre
          wallet encode keys p valid check S T U V fitI st seen
       else pure (none,false,false,false))
  let actual := fun st : (KStage × Cache) =>
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
        keys p valid check S T U V st.1) st.2
  have law : (setup >>= traced) =ᵈ (setup >>= actual) := by
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro st seen
    simp only [traced,dite_eq_left seen,actual]
    exact registeredEvidenceAnnotatedSelectedReportSuffix_project base I v parsed req source
      schema choose pre wallet encode keys p valid check S T U V fitI st seen
  apply law.trans
  change _ =ᵈ Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
        keys p valid check S T U V) (fun _ => none)
  rw [rawRun_bind,map_bind]
  rfl

end DeviceBinding.AnonymousEnrollment.Search
