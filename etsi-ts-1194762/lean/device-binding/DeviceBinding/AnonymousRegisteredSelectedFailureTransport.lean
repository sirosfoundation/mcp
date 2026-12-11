-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredRelationSelectedBound
import DeviceBinding.AnonymousRegisteredAnnotatedFailureTransport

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
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

/-- Frozen unexplained completion has exactly the same probability on the
four-field sampled-H trace as on registeredEvidenceRun. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_unexplained_eq
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (check : Obs → Bool)
    (S T U V : Nat) (fits : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid checkRun S T U V fits)}[
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] =
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[completedButUnexplained base I v schema encode p valid S T U V check z] := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_evidence base I v parsed req source
    schema choose pre wallet encode p valid checkRun S T U V fits).prEvent_eq
    (fun oe => completedButUnexplained base I v schema encode p valid S T U V check
      (oe,fun _ => []))
  rw [prEvent_map] at law
  rw [prEvent_map] at law
  exact law

/-- The selected-report trace charges T0 to the sampled issuer-key mismatch. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_issuerMismatch_le
    (p : Profile) (valid : base.transfer.Valid)
    (checkRun : I.PK → ByteArray → Obs → Bool) (issuer : I.PK)
    (S T U V : Nat) (fits : limbs*base.transfer.reps ≤ 65536) :
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid checkRun S T U V fits)}[
      EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] ≤
      Pr{let k ← I.keyGen}[I.pk k ≠ issuer] := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_evidence base I v parsed req source
    schema choose pre wallet encode p valid checkRun S T U V fits).prEvent_eq
    (fun oe => EvidenceIssuerMismatch base I schema issuer (oe,fun _ => []))
  rw [prEvent_map] at law
  rw [prEvent_map] at law
  rw [law]
  exact evidenceRun_issuerMismatch_le base I v parsed req source schema choose pre wallet encode
    issuer p S T U V

end DeviceBinding.AnonymousEnrollment.Search
