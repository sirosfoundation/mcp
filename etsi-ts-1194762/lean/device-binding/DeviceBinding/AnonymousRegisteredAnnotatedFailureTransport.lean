-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAnnotatedException
import DeviceBinding.AnonymousRegisteredFailureSplit
import DeviceBinding.AnonymousRegisteredIssuerKeyTrace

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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- Erasing the sampled public H, issuer key, and reports gives the evidence
marginal of the original registered execution. -/
theorem registeredEvidenceAnnotatedReportRun_evidence (p : Profile) (S T U V : Nat)
    (fits : limbs*base.transfer.reps ≤ 65536) :
    (fun z => Option.map (fun x => x.2.2) z.1) <$>
      registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V fits =ᵈ
    (fun z => z.1) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  have trace := (registeredEvidenceAnnotatedReportRun_project_report base I v parsed req source
    schema choose pre wallet encode p S T U V fits).map Prod.fst
  have real := registeredEvidenceReportRun_evidence base I v parsed req source schema choose pre
    wallet encode p S T U V
  simpa only [Functor.map_map,Function.comp_def] using trace.trans real


/-- The frozen completed-but-unexplained event has exactly the same
probability on the sampled-H trace after erasing analysis data. Its predicate
uses the registered evidence and is independent of the output log. -/
theorem registeredEvidenceAnnotatedReportRun_unexplained_eq (p : Profile) (S T U V : Nat)
    (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (fits : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] =
    Pr{let z ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      completedButUnexplained base I v schema encode p valid S T U V check z] := by
  have law := (registeredEvidenceAnnotatedReportRun_evidence base I v parsed req source schema
    choose pre wallet encode p S T U V fits).prEvent_eq
    (fun oe => completedButUnexplained base I v schema encode p valid S T U V check (oe,fun _ => []))
  rw [prEvent_map] at law
  rw [prEvent_map] at law
  exact law


/-- The configured-issuer mismatch is exactly the same event on the
report-aware trace after erasing analysis data. -/
theorem registeredEvidenceAnnotatedReportRun_issuerMismatch_eq (p : Profile) (S T U V : Nat)
    (issuer : I.PK) (fits : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] =
    Pr{let z ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      EvidenceIssuerMismatch base I schema issuer z] := by
  have law := (registeredEvidenceAnnotatedReportRun_evidence base I v parsed req source schema
    choose pre wallet encode p S T U V fits).prEvent_eq
    (fun oe => EvidenceIssuerMismatch base I schema issuer (oe,fun _ => []))
  rw [prEvent_map] at law
  rw [prEvent_map] at law
  exact law

/-- The T0 issuer mismatch on the report-aware trace has the approved
key-generation probability term. -/
theorem registeredEvidenceAnnotatedReportRun_issuerMismatch_le (p : Profile) (S T U V : Nat)
    (issuer : I.PK) (fits : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] ≤
    Pr{let k ← I.keyGen}[I.pk k ≠ issuer] := by
  rw [registeredEvidenceAnnotatedReportRun_issuerMismatch_eq base I v parsed req source schema
    choose pre wallet encode p S T U V issuer fits]
  exact evidenceRun_issuerMismatch_le base I v parsed req source schema choose pre wallet encode issuer p S T U V

end DeviceBinding.AnonymousEnrollment.Search
