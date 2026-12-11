-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedFamilyReach
import DeviceBinding.AnonymousRegisteredReachedBreakAtomic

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
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Row" => LayoutRow base × WalletLog honest
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool

/-- Selected hash or BBS B0 collision on the sampled H and exact evidence. -/
def RegisteredAnnotatedSelectedBreak (z : TraceOut) : Prop :=
  ∃ H k e, z.1 = some (H,(k,e)) ∧
    ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check H
      (some e,fun _ => [])

omit [SampleableType Nonce] in
/-- The selected checker detects either selected-hash or BBS B0 collision
at the same total base SHA table H. -/
theorem selectedAuditAt_reached_detects (H : ByteArray → BindingDigest) (e : E)
    (hit : ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check H
      (some e,fun _ => [])) :
    selectedAuditAt base I v parsed schema encode p valid S T U V
      (fun _ _ => check) H (some e) = true := by
  obtain ⟨e0,z,a,b,bbs,some_e,⟨picked,ha,hb,hbb⟩,collision⟩ := hit
  have ee : e = e0 := Option.some.inj some_e
  subst e0
  simp only [selectedAuditAt,registeredComparisonList,bind,Option.bind_some,picked,ha,hb,hbb,
    pure,Option.getD_some]
  obtain ⟨c,mem,collision⟩ := selectedComparisons_detect base I v parsed p
    (pickedViews base p a b z) bbs H collision
  exact List.any_eq_true.mpr
    ⟨c.inputs H,List.mem_map.mpr ⟨c,mem,rfl⟩,decide_eq_true collision⟩


variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest

/-- On one reached suffix, the selected flag is exactly the checker at the
same retained H and evidence. -/
theorem registeredKeyedSelectedReportAnnotatedSuccess_flag
    (keys : Fin honest → EnrollmentSecret)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k0 : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k0,ctx),n))
    (z : TraceOut)
    (reached : z ∈ support (registeredKeyedSelectedReportAnnotatedSuccess base I v parsed req source
      schema choose pre wallet encode keys p valid (fun _ _ => check) S T U V fitI st seen k0 ctx n prepared))
    (H : ByteArray → BindingDigest) (k : I.K) (e : E)
    (outEq : z.1 = some (H,(k,e))) :
    z.2.2.2 = selectedAuditAt base I v parsed schema encode p valid S T U V
      (fun _ _ => check) H (some e) := by
  unfold registeredKeyedSelectedReportAnnotatedSuccess at reached
  rw [support_map] at reached
  obtain ⟨⟨H0,rows⟩,_,rfl⟩ := reached
  cases hE : registeredEvidence base I schema p ctx n st.1.1.1.2 rows with
  | none => simp [hE] at outEq
  | some e0 =>
    simp only [hE,Option.map_some,Option.some.injEq] at outEq
    have H_eq : H0 = H := congrArg Prod.fst outEq
    have e_eq : e0 = e := congrArg (fun x => x.2.2) outEq
    subst H
    subst e
    simp only [hE]

/-- At every reached full-run output, a selected collision at retained H
forces the selected audit flag. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_selected_flag
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (z : TraceOut)
    (reached : z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fitI))
    (bad : RegisteredAnnotatedSelectedBreak base I v parsed schema p valid S T U V check z) :
    z.2.2.2 = true := by
  obtain ⟨H,k,e,outEq,hit⟩ := bad
  unfold registeredEvidenceAnnotatedSelectedReportRun at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,_,later⟩ := reached
  rw [mem_support_bind_iff] at later
  obtain ⟨st,seen,reach⟩ := later
  simp only [dite_eq_left seen] at reach
  unfold registeredEvidenceAnnotatedSelectedReportSuffix at reach
  split at reach
  · simp only [support_pure,Set.mem_singleton_iff] at reach
    subst z
    cases outEq
  · rename_i k0 ctx n prepared
    rw [registeredKeyedSelectedReportAnnotatedSuccess_flag base I v parsed schema encode p valid S T U V check
      req source choose pre wallet keys fitI st seen k0 ctx n prepared z reach
      H k e outEq]
    exact selectedAuditAt_reached_detects base I v parsed schema encode p valid S T U V check H e hit

/-- The probability of a selected collision on the sampled H is no larger
than the selected checker flag on that very registered run. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_selected_le_flag
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    let run := registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid (fun _ _ => check) S T U V fitI
    Pr{let z ← run}[RegisteredAnnotatedSelectedBreak base I v parsed schema p valid S T U V check z] ≤
      Pr{let z ← run}[z.2.2.2 = true] := by
  intro run
  exact prEvent_mono_of_support run _ _ (fun z hz bad =>
    registeredEvidenceAnnotatedSelectedReportRun_selected_flag base I v parsed schema encode p valid S T U V
      check req source choose pre wallet fitI z hz bad)

end DeviceBinding.AnonymousEnrollment.Search
