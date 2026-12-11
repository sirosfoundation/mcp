-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedSelectedProjection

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
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool

/-- On one reached selected-report suffix, an exception on the exact H and
physical rows is detected by its prior or field report. -/
theorem registeredKeyedSelectedReportAnnotatedSuccess_exception_flags
    (keys : Fin honest → EnrollmentSecret)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k0 : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k0,ctx),n))
    (z : TraceOut)
    (reached : z ∈ support (registeredKeyedSelectedReportAnnotatedSuccess base I v parsed req source
      schema choose pre wallet encode keys p valid (fun _ _ => check) S T U V fitI st seen k0 ctx n prepared))
    (exc : RegisteredAnnotatedException base I schema p S T U V check
      (z.1,z.2.1,z.2.2.1)) :
    z.2.1 = true ∨ z.2.2.1 = true := by
  unfold registeredKeyedSelectedReportAnnotatedSuccess at reached
  rw [support_map] at reached
  obtain ⟨⟨H0,rows⟩,_,rfl⟩ := reached
  obtain ⟨H,k2,e,outEq,bad⟩ := exc
  cases hE : registeredEvidence base I schema p ctx n st.1.1.1.2 rows with
  | none => simp [hE] at outEq
  | some e0 =>
    simp only [hE,Option.map_some,Option.some.injEq] at outEq
    have H_eq : H0 = H := congrArg Prod.fst outEq
    have e_eq : e0 = e := congrArg (fun x => x.2.2) outEq
    subst H
    subst e
    exact registeredEvidence_exception_flags base I schema p S T U V check ctx n
      st.1.1.1.2 rows e0 hE H0 bad

/-- The selected-report full run preserves this same-H exception cover. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_exception_flags
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (z : TraceOut)
    (reached : z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fitI))
    (exc : RegisteredAnnotatedException base I schema p S T U V check
      (z.1,z.2.1,z.2.2.1)) :
    z.2.1 = true ∨ z.2.2.1 = true := by
  unfold registeredEvidenceAnnotatedSelectedReportRun at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,_,later⟩ := reached
  rw [mem_support_bind_iff] at later
  obtain ⟨st,seen,hit⟩ := later
  simp only [dite_eq_left seen] at hit
  unfold registeredEvidenceAnnotatedSelectedReportSuffix at hit
  split at hit
  · simp only [support_pure,Set.mem_singleton_iff] at hit
    subst z
    obtain ⟨H,k,e,he,_⟩ := exc
    cases he
  · rename_i k0 ctx n prepared
    exact registeredKeyedSelectedReportAnnotatedSuccess_exception_flags base I v parsed req source
      schema choose pre wallet encode p valid S T U V check keys fitI st seen k0 ctx n
      prepared z hit exc

/-- The new selected-report trace charges its search exception to T1/T2
flags measured on the very same output. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_exception_le_flags
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    let run := registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid (fun _ _ => check) S T U V fitI
    Pr{let z ← run}[RegisteredAnnotatedException base I schema p S T U V check
      (z.1,z.2.1,z.2.2.1)] ≤
      Pr{let z ← run}[z.2.1 = true] + Pr{let z ← run}[z.2.2.1 = true] := by
  intro run
  exact (prEvent_mono_of_support run _ _ (fun z hz exc =>
    registeredEvidenceAnnotatedSelectedReportRun_exception_flags base I v parsed req source schema
      choose pre wallet encode p valid S T U V check fitI z hz exc)).trans
      (prEvent_or_le run _ _)

end DeviceBinding.AnonymousEnrollment.Search
