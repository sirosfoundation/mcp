-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedReportRun
import DeviceBinding.AnonymousRegisteredUnexplainedReportLaw

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryTrials Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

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

/-- Erasing the issuer key in the keyed report suffix yields the ordinary
 evidence report after the same recorded setup. -/
theorem registeredEvidenceKeyedReportAfter_project (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : KStage) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
      registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V st =
    (fun z => (evidenceOfStageRows base I schema p (forgetKeyStage base I schema st) z.1,
      z.2.1,z.2.2)) <$>
      registeredSearchReport base
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V
          (forgetKeyStage base I schema st)) p S T U V st.1.1.2 := by
  rcases st with ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none =>
    simp [registeredEvidenceKeyedReportAfter,registeredSearchAfter,evidenceOfStageRows,
      forgetKeyStage,forgetKeyCaptured,registeredSearchReport,registeredFieldB0Report,
      registeredPriorPinProbe,registeredFieldB0Pairs,readFieldB0Pairs]
  | some item =>
    rcases item with ⟨⟨k,ctx⟩,n⟩
    simp [registeredEvidenceKeyedReportAfter,registeredSearchAfter,evidenceOfStageRows,
      forgetKeyStage,forgetKeyCaptured,Functor.map_map,Option.map_map,Function.comp_def]


/-- Erasing the issuer key in the measured keyed report recovers the
registered evidence report law, including both T1/T2 flags. -/
theorem registeredEvidenceKeyedReportRun_project (p : Profile) (S T U V : Nat) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
      registeredEvidenceKeyedReportRun base I v parsed req source schema choose pre wallet encode p S T U V =
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  unfold registeredEvidenceKeyedReportRun registeredEvidenceReportRun
  simp only [map_bind]
  apply bind_congr
  intro keys
  have raw :
      (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2)) <$>
        (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
          registeredEvidenceKeyedReportAfter base I v parsed req source schema wallet encode keys p S T U V) =
      registeredEvidenceReportExperiment base I v parsed req source schema choose pre wallet encode
        keys p S T U V := by
    unfold registeredEvidenceReportExperiment
    rw [map_bind,← registeredSearchSetupRawKeyed_project base I schema choose pre keys,
      bind_map_left]
    apply bind_congr
    intro st
    exact registeredEvidenceKeyedReportAfter_project base I v parsed req source schema wallet encode
      keys p S T U V st
  have law := congrArg
    (fun P : OracleComp Raw (Option E × Bool × Bool) =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none)) raw
  simpa only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map,
    Function.comp_def] using law


/-- Erasing the sampled public H and issuer key recovers the measured report
on the actual registered evidence run, with the two flags still joint. -/
theorem registeredEvidenceAnnotatedReportRun_project_report (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => (Option.map (fun x => x.2.2) z.1,z.2.1,z.2.2)) <$>
      registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V fitI =ᵈ
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  have trace := (registeredEvidenceAnnotatedReportRun_project base I v parsed req source schema
    choose pre wallet encode p S T U V fitI).map
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2))
  have keyed := registeredEvidenceKeyedReportRun_project base I v parsed req source schema
    choose pre wallet encode p S T U V
  simpa only [Functor.map_map,Function.comp_def,Option.map_map] using
    trace.trans (by rw [keyed])


/-- The prior-read flag of the sampled-H trace has exactly the measured
registered-evidence report law. -/
theorem registeredEvidenceAnnotatedReportRun_prior_eq (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fitI}[z.2.1 = true] =
    Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[z.2.1 = true] := by
  have law := (registeredEvidenceAnnotatedReportRun_project_report base I v parsed req source
    schema choose pre wallet encode p S T U V fitI).prEvent_eq (fun z => z.2.1 = true)
  simpa only [prEvent_map] using law

/-- The field/B0 collision flag of the sampled-H trace has exactly the
measured registered-evidence report law. -/
theorem registeredEvidenceAnnotatedReportRun_field_eq (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fitI}[z.2.2 = true] =
    Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[z.2.2 = true] := by
  have law := (registeredEvidenceAnnotatedReportRun_project_report base I v parsed req source
    schema choose pre wallet encode p S T U V fitI).prEvent_eq (fun z => z.2.2 = true)
  simpa only [prEvent_map] using law

/-- Same-run numeric prior-read charge for the sampled-H evidence trace. -/
theorem registeredEvidenceAnnotatedReportRun_prior_le (p : Profile) (S T U V : Nat)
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
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      z.2.1 = true] ≤
      (qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal))) := by
  intro qPre qOriginal
  rw [registeredEvidenceAnnotatedReportRun_prior_eq base I v parsed req source schema choose pre wallet encode p S T U V fits]
  exact registeredEvidenceReportRun_prior_le base I v parsed req source schema choose pre wallet encode p S T U V tail addresses encodeInj sameNonce pairing bp2 fits qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point

/-- Same-run numeric field/B0 collision charge for the sampled-H evidence trace. -/
theorem registeredEvidenceAnnotatedReportRun_field_le (p : Profile) (S T U V : Nat)
    (fits : limbs*base.transfer.reps ≤ 65536) (qKeys qIssue h s r : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      z.2.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro Q
  rw [registeredEvidenceAnnotatedReportRun_field_eq base I v parsed req source schema choose pre wallet encode p S T U V fits]
  exact registeredEvidenceReportRun_field_le base I v parsed req source schema choose pre wallet encode p S T U V qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound

end DeviceBinding.AnonymousEnrollment.Search
