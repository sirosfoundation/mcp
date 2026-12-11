-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedReportTrace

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

/-- The raw keyed evidence report after a reached setup. On abort, there are
no rows and both report flags are false. -/
noncomputable def registeredEvidenceKeyedReportAfter (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : KStage) :
    OracleComp Raw (Option (I.K × E) × Bool × Bool) :=
  match st.1.1.1 with
  | none => pure (none,false,false)
  | some ((k,ctx),n) =>
    (fun z => ((registeredEvidence base I schema p ctx n st.1.1.2 z.1).map (Prod.mk k),
      z.2.1,z.2.2)) <$>
      registeredSearchReport base
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.2 st.2) p S T U V st.1.1.2

/-- A report-aware analytical suffix retains the sampled H and both T1/T2
flags at every reached keyed setup. -/
noncomputable def registeredEvidenceAnnotatedReportSuffix (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool) :=
  match prepared : st.1.1.1.1 with
  | none => pure (none,false,false)
  | some ((k,ctx),n) =>
    registeredKeyedReportAnnotatedSuccess base I v parsed req source schema choose pre wallet encode
      keys p S T U V fitI st seen k ctx n prepared

/-- Erasing H from the reached report suffix yields the raw keyed report
with evidence and both flags jointly retained. -/
theorem registeredEvidenceAnnotatedReportSuffix_project (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
      registeredEvidenceAnnotatedReportSuffix base I v parsed req source schema choose pre wallet encode
        keys p S T U V fitI st seen =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
        st.2 := by
  unfold registeredEvidenceAnnotatedReportSuffix
  split
  · simp [registeredEvidenceKeyedReportAfter, Signing.Table.run, *]
  · rename_i k ctx n prepared
    have law := registeredKeyedReportAnnotatedSuccess_project base I v parsed req source schema
      choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared
    simpa [registeredEvidenceKeyedReportAfter,prepared,Signing.Table.run,runPublic,
      simulateQ_map,StateT.run_map,Functor.map_map,Function.comp_def] using law


/-- The measured keyed evidence run retains its issuer key and both T1/T2
report flags on the actual raw setup and suffix. -/
noncomputable def registeredEvidenceKeyedReportRun (p : Profile) (S T U V : Nat) :
    ProbComp (Option (I.K × E) × Bool × Bool) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)

/-- The report-aware analytical run samples H jointly with the keyed
 evidence and both T1/T2 flags. -/
noncomputable def registeredEvidenceAnnotatedReportRun (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool) := do
  let keys ← sampleHonestKeys honest
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)
  let st ← setup
  if seen : st ∈ support setup then
    registeredEvidenceAnnotatedReportSuffix base I v parsed req source schema choose pre wallet encode
      keys p S T U V fitI st seen
  else pure (none,false,false)

/-- Erasing sampled H from the report trace yields the measured keyed
 evidence report with both flags jointly retained. -/
theorem registeredEvidenceAnnotatedReportRun_project (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
      registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V fitI =ᵈ
      registeredEvidenceKeyedReportRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  unfold registeredEvidenceAnnotatedReportRun registeredEvidenceKeyedReportRun
  simp only [map_bind]
  apply EvalDistEq.bind_right
  intro keys
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys)
    (fun _ => none)
  let traced := fun st : (KStage × Cache) =>
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
      (if seen : st ∈ support setup then
        registeredEvidenceAnnotatedReportSuffix base I v parsed req source schema choose pre wallet encode
          keys p S T U V fitI st seen else pure (none,false,false))
  let actual := fun st : (KStage × Cache) =>
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V st.1) st.2
  have law : (setup >>= traced) =ᵈ (setup >>= actual) := by
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro st seen
    simp only [traced,dite_eq_left seen,actual]
    exact registeredEvidenceAnnotatedReportSuffix_project base I v parsed req source schema
      choose pre wallet encode keys p S T U V fitI st seen
  apply law.trans
  change _ =ᵈ Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)
  rw [rawRun_bind,map_bind]
  rfl

end DeviceBinding.AnonymousEnrollment.Search
