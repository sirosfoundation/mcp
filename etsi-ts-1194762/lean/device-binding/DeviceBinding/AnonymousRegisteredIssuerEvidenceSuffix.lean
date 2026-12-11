-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredIssuerNonceGame
import DeviceBinding.AnonymousRegisteredKeyedPhysicalRows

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

/-- The actual keyed evidence suffix, conditional on one reached setup, is
exactly the annotated physical row experiment with the retained issuer key.
The analytical SHA table is sampled in that same row experiment. -/
theorem registeredEvidenceAfterKeyed_annotated (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × SharedShaXmd.Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ∃ ks : Finset ByteArray,
      ((fun z => (registeredEvidence base I schema p ctx n st.1.1.1.2 z.2).map (Prod.mk k)) <$>
        annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
          st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1) st.2 := by
  obtain ⟨suffix,ks,law⟩ := registeredKeyedStage_annotatedRows base I v parsed req source schema
    choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared
  refine ⟨ks, ?_⟩
  rw [suffix]
  let f := fun rows => (registeredEvidence base I schema p ctx n st.1.1.1.2 rows).map (Prod.mk k)
  have mapped := law.map f
  simpa only [f, Signing.Table.run, runPublic, simulateQ_map, StateT.run_map,
    Functor.map_map, Function.comp_def] using mapped


local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- A total analytical suffix: on every reached keyed prefix it uses the
finite exterior supplied by the actual-row coupling. -/
noncomputable def registeredEvidenceAnnotatedSuffix (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × SharedShaXmd.Cache) : ProbComp (Option (I.K × E)) :=
  match prepared : st.1.1.1.1 with
  | none => pure none
  | some ((k,ctx),n) =>
    let ks : Finset ByteArray :=
      if seen : st ∈ support (runPublic
          (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)) then
        Classical.choose (registeredEvidenceAfterKeyed_annotated base I v parsed req source schema
          choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
      else ∅
    (fun z => (registeredEvidence base I schema p ctx n st.1.1.1.2 z.2).map (Prod.mk k)) <$>
      annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val
        st.1.1.1.2 ks keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V

/-- On every actual reached prefix the analytical suffix has the exact keyed
evidence distribution, including the registration-abort branch. -/
theorem registeredEvidenceAnnotatedSuffix_eq (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × SharedShaXmd.Cache)
    (seen : st ∈ support (runPublic
      (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    registeredEvidenceAnnotatedSuffix base I v parsed req source schema choose pre wallet encode
      keys p S T U V fitI st =ᵈ
    Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st.1) st.2 := by
  unfold registeredEvidenceAnnotatedSuffix
  split
  · simp [registeredEvidenceAfterKeyed, Signing.Table.run, *]
  · rename_i k ctx n prepared
    have law := Classical.choose_spec (registeredEvidenceAfterKeyed_annotated base I v parsed req
      source schema choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
    simpa [seen] using law

/-- The full actual keyed evidence run can use the annotated physical suffix
without changing its distribution. The issuer key and all row outcomes remain
joint; no selection is made after an unrelated sample. -/
noncomputable def registeredEvidenceAnnotatedRun (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) : ProbComp (Option (I.K × E)) := do
  let keys ← sampleHonestKeys honest
  let st ← runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)
  registeredEvidenceAnnotatedSuffix base I v parsed req source schema choose pre wallet encode
    keys p S T U V fitI st

theorem registeredEvidenceAnnotatedRun_eq (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    registeredEvidenceAnnotatedRun base I v parsed req source schema choose pre wallet encode
      p S T U V fitI =ᵈ
    registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  unfold registeredEvidenceAnnotatedRun registeredEvidenceKeyedRun
  apply _root_.EvalDistEq.bind_right
  intro keys
  have law := OracleComp.EvalDistEq.bind_congr_of_support
    (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))
    (fun st seen => registeredEvidenceAnnotatedSuffix_eq base I v parsed req source schema
      choose pre wallet encode keys p S T U V fitI st seen)
  apply law.trans
  change _ =ᵈ Prod.fst <$> runPublic
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)
  rw [rawRun_bind, map_bind]
  rfl

end DeviceBinding.AnonymousEnrollment.Search
