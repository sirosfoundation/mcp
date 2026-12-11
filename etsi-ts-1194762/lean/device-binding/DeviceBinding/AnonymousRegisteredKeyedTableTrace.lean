-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerEvidenceSuffix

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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- A trace suffix is defined on a reached keyed prefix, retaining the
sampled analytical SHA table on successful evidence. -/
noncomputable def registeredEvidenceAnnotatedTraceSuffix (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic
      (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E))) :=
  match prepared : st.1.1.1.1 with
  | none => pure none
  | some ((k,ctx),n) =>
    let ks : Finset ByteArray := Classical.choose
      (registeredEvidenceAfterKeyed_annotated base I v parsed req source schema
        choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
    (fun z => (registeredEvidence base I schema p ctx n st.1.1.1.2 z.2).map
      (fun e => (z.1,(k,e)))) <$>
      annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
        st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V

/-- Erasing the SHA table of a reached trace suffix gives the exact keyed
suffix under the same prefix cache. -/
theorem registeredEvidenceAnnotatedTraceSuffix_project (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic
      (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    (Option.map Prod.snd) <$>
      registeredEvidenceAnnotatedTraceSuffix base I v parsed req source schema choose pre wallet encode
        keys p S T U V fitI st seen =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1)
        st.2 := by
  unfold registeredEvidenceAnnotatedTraceSuffix
  split
  · simp [registeredEvidenceAfterKeyed, Signing.Table.run, *]
  · rename_i k ctx n prepared
    have law := Classical.choose_spec (registeredEvidenceAfterKeyed_annotated base I v parsed
      req source schema choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
    simpa [registeredEvidenceAfterKeyed, prepared, Functor.map_map, Option.map_map, Function.comp_def] using law

/-- A full analytical execution retains the sampled SHA table together with
issuer key and evidence, only on the successful registration branch. -/
noncomputable def registeredEvidenceAnnotatedTraceRun (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E))) := do
  let keys ← sampleHonestKeys honest
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys) (fun _ => none)
  let st ← setup
  if seen : st ∈ support setup then
    registeredEvidenceAnnotatedTraceSuffix base I v parsed req source schema choose pre wallet encode
      keys p S T U V fitI st seen
  else pure none

/-- The table-bearing trace has exactly the keyed evidence marginal after
its analytical table is erased. -/
theorem registeredEvidenceAnnotatedTraceRun_project (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (Option.map Prod.snd) <$>
      registeredEvidenceAnnotatedTraceRun base I v parsed req source schema choose pre wallet encode
        p S T U V fitI =ᵈ
      registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  unfold registeredEvidenceAnnotatedTraceRun registeredEvidenceKeyedRun
  simp only [map_bind]
  apply EvalDistEq.bind_right
  intro keys
  let setup := runPublic (registeredSearchSetupRawKeyed base I schema choose pre (Nonce := Nonce) keys) (fun _ => none)
  let traced := fun st : (KStage × SharedShaXmd.Cache) =>
    (Option.map Prod.snd) <$> (if seen : st ∈ support setup then
      registeredEvidenceAnnotatedTraceSuffix base I v parsed req source schema choose pre wallet encode
        keys p S T U V fitI st seen else pure none)
  let actual := fun st : (KStage × SharedShaXmd.Cache) =>
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1) st.2
  have law : (setup >>= traced) =ᵈ (setup >>= actual) := by
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro st seen
    simp only [traced,dite_eq_left seen,actual]
    exact registeredEvidenceAnnotatedTraceSuffix_project base I v parsed req source schema
      choose pre wallet encode keys p S T U V fitI st seen
  apply law.trans
  change _ =ᵈ Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)
  rw [rawRun_bind,map_bind]
  rfl

end DeviceBinding.AnonymousEnrollment.Search
