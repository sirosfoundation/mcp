-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedReportProjection
import DeviceBinding.AnonymousRegisteredExceptionEvents
import DeviceBinding.AnonymousRegisteredEvidencePrefix

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryTrials Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (p : Profile) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The exception event retains exactly the public SHA interpretation sampled
with the registered evidence and its physical rows. -/
def RegisteredAnnotatedException
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool) : Prop :=
  ∃ H k e, z.1 = some (H,(k,e)) ∧
    rowsSearchExceptional base p check (PrefixHashRead.shakeRootAt e.preNonceReads)
      (fun q => PrefixHashRead.shaAt q e.preNonceReads) H e.rows S T U V

omit [SampleableType Nonce] in
/-- For evidence formed from physical rows, every search exception triggers
one of the two reports computed on those very rows and the same H. -/
theorem registeredEvidence_exception_flags (ctx : Ctx) (n : Nonce)
    (reads : List PrefixHashRead) (rows : List Row) (e : E)
    (evidenceEq : registeredEvidence base I schema p ctx n reads rows = some e)
    (H : ByteArray → BindingDigest)
    (exc : rowsSearchExceptional base p check (PrefixHashRead.shakeRootAt e.preNonceReads)
      (fun q => PrefixHashRead.shaAt q e.preNonceReads) H e.rows S T U V) :
    fixedPriorScore p limbs base.transfer.reps reads H
      (rows.getLast?.bind (fun row => row.1.forkCenter)) = true ∨
    fieldB0Hit H (registeredFieldB0Pairs base p S T U V rows) = true := by
  have rowsEq := registeredEvidence_some_rows base I schema p ctx n reads rows e evidenceEq
  have readsEq := (registeredEvidence_prefix base I schema p ctx n reads rows e evidenceEq).2.2.2.2
  have event : EvidenceSearchExceptionalAt base I schema p S T U V check H
      (some e,fun _ => []) := ⟨e,rfl,exc⟩
  rcases evidenceSearchExceptionalAt_split base I schema p S T U V check H
      (some e,fun _ => []) event with prior | field
  · obtain ⟨e2,he,hflag⟩ := prior
    have ee : e = e2 := Option.some.inj he
    subst e2
    exact Or.inl (by simpa only [readsEq,rowsEq] using hflag)
  · obtain ⟨e2,he,hflag⟩ := field
    have ee : e = e2 := Option.some.inj he
    subst e2
    exact Or.inr (by simpa only [rowsEq] using hflag)


variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest

/-- On every reached successful suffix output, a search exception at the
sampled H forces one of its two measured report flags. -/
theorem registeredKeyedReportAnnotatedSuccess_exception_flags
    (keys : Fin honest → EnrollmentSecret)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n))
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool)
    (reached : z ∈ support (registeredKeyedReportAnnotatedSuccess base I v parsed req source
      schema choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared))
    (exc : RegisteredAnnotatedException base I schema p S T U V check z) :
    z.2.1 = true ∨ z.2.2 = true := by
  unfold registeredKeyedReportAnnotatedSuccess at reached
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


/-- The suffix report flags cover every exceptional sampled-H output,
including the registration-abort branch. -/
theorem registeredEvidenceAnnotatedReportSuffix_exception_flags
    (keys : Fin honest → EnrollmentSecret)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool)
    (reached : z ∈ support (registeredEvidenceAnnotatedReportSuffix base I v parsed req source
      schema choose pre wallet encode keys p S T U V fitI st seen))
    (exc : RegisteredAnnotatedException base I schema p S T U V check z) :
    z.2.1 = true ∨ z.2.2 = true := by
  unfold registeredEvidenceAnnotatedReportSuffix at reached
  split at reached
  · simp only [support_pure,Set.mem_singleton_iff] at reached
    subst z
    obtain ⟨H,k,e,he,_⟩ := exc
    cases he
  · rename_i k ctx n prepared
    exact registeredKeyedReportAnnotatedSuccess_exception_flags base I schema p S T U V check
      v parsed req source choose pre wallet encode keys fitI st seen k ctx n prepared z reached exc

/-- The same-H exception cover holds on the full report-aware registered run. -/
theorem registeredEvidenceAnnotatedReportRun_exception_flags
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool)
    (reached : z ∈ support (registeredEvidenceAnnotatedReportRun base I v parsed req source
      schema choose pre wallet encode p S T U V fitI))
    (exc : RegisteredAnnotatedException base I schema p S T U V check z) :
    z.2.1 = true ∨ z.2.2 = true := by
  unfold registeredEvidenceAnnotatedReportRun at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,_,later⟩ := reached
  rw [mem_support_bind_iff] at later
  obtain ⟨st,seen,hit⟩ := later
  simp only [dite_eq_left seen] at hit
  exact registeredEvidenceAnnotatedReportSuffix_exception_flags base I schema p S T U V check
    v parsed req source choose pre wallet encode keys fitI st seen z hit exc


/-- The probability of an actual sampled-H search exception is charged to
both reports measured on that same registered execution. -/
theorem registeredEvidenceAnnotatedReportRun_exception_le_reports
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    let run := registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre
      wallet encode p S T U V fitI
    Pr{let z ← run}[RegisteredAnnotatedException base I schema p S T U V check z] ≤
      Pr{let z ← run}[z.2.1 = true] + Pr{let z ← run}[z.2.2 = true] := by
  intro run
  exact (prEvent_mono_of_support run _ _ (fun z reached exc =>
    registeredEvidenceAnnotatedReportRun_exception_flags base I schema p S T U V check
      v parsed req source choose pre wallet encode fitI z reached exc)).trans
      (prEvent_or_le run _ _)


/-- Numeric T1/T2 charge for search exceptions at the sampled H of the
actual registered evidence trace. The source query premise is restricted
to encoded nonces. -/
theorem registeredEvidenceAnnotatedReportRun_exception_le
    (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail)
    (encodeInj : Function.Injective encode)
    (sameNonce : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (fits : limbs*base.transfer.reps ≤ 65536) (qKeys qIssue h s r : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      RegisteredAnnotatedException base I schema p S T U V check z] ≤
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      (((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)) := by
  intro qPre qOriginal Q
  have cover := registeredEvidenceAnnotatedReportRun_exception_le_reports base I schema p S T U V
    check v parsed req source choose pre wallet encode fits
  have prior := registeredEvidenceAnnotatedReportRun_prior_le base I v parsed req source schema
    choose pre wallet encode p S T U V tail addresses encodeInj sameNonce pairing bp2 fits
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point
  have field := registeredEvidenceAnnotatedReportRun_field_le base I v parsed req source schema
    choose pre wallet encode p S T U V fits qKeys qIssue h s r keyBound issueBound walletBound
    signBound sourceBound
  exact cover.trans (add_le_add prior field)

end DeviceBinding.AnonymousEnrollment.Search
