-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedFailureTransport
import DeviceBinding.AnonymousRegisteredSelectedCombinedProjection
import DeviceBinding.AnonymousRegisteredSelectedTraceException

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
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
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (I.K ×
  RegisteredEvidence schema base I.PK Nonce honest controlled)) × Bool × Bool × Bool

/-- A pointwise same-H cover bounds frozen unexplained completion by T0,
the reported T1/T2 exception, and a named clean-case residual. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_union
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : Obs → Bool) (issuer : I.PK)
    (fits : limbs*base.transfer.reps ≤ 65536)
    (residual : TraceOut → Prop)
    (cover : ∀ z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I v parsed
      req source schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits),
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => []) →
      (EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
       RegisteredAnnotatedException base I schema p S T U V check
         (z.1,z.2.1,z.2.2.1)) ∨ residual z) :
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet
      encode p S T U V)}[completedButUnexplained base I v schema encode p valid S T U V check z] ≤
    (Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits)}[
      EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] +
     Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits)}[
      RegisteredAnnotatedException base I schema p S T U V check
        (z.1,z.2.1,z.2.2.1)]) +
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits)}[
      residual z] := by
  rw [← registeredEvidenceAnnotatedSelectedReportRun_unexplained_eq base I v parsed req
    source schema choose pre wallet encode p valid (fun _ _ => check) check S T U V fits]
  let run := registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
    choose pre wallet encode p valid (fun _ _ => check) S T U V fits
  exact (prEvent_mono_of_support run _ _ (fun z hz bad => cover z hz bad)).trans
    ((prEvent_or_le run _ _).trans
      (add_le_add (prEvent_or_le run _ _) le_rfl))

/-- Numeric T0/T1/T2 union on the four-field sampled-H trace. The
clean-case residual remains explicit for the T3–T8 game reductions. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_numeric_union
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : Obs → Bool) (issuer : I.PK)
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
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν)
    (residual : TraceOut → Prop)
    (cover : ∀ z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I v parsed
      req source schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits),
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => []) →
      (EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
       RegisteredAnnotatedException base I schema p S T U V check
         (z.1,z.2.1,z.2.2.1)) ∨ residual z) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet
      encode p S T U V)}[completedButUnexplained base I v schema encode p valid S T U V check z] ≤
    (Pr{let k ← I.keyGen}[I.pk k ≠ issuer] +
      (((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
       (((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)))) +
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits)}[
      residual z] := by
  intro qPre qOriginal Q
  have split := registeredEvidenceAnnotatedSelectedReportRun_union base I v parsed req source
    schema choose pre wallet encode p S T U V valid check issuer fits residual cover
  have t0 := registeredEvidenceAnnotatedSelectedReportRun_issuerMismatch_le base I v parsed req
    source schema choose pre wallet encode p valid (fun _ _ => check) issuer S T U V fits
  have exc := registeredEvidenceAnnotatedSelectedReportRun_exception_le_flags base I v parsed
    req source schema choose pre wallet encode p valid S T U V check fits
  have t1 := registeredEvidenceAnnotatedSelectedReportRun_prior_le base I v parsed req source
    schema choose pre wallet encode p valid (fun _ _ => check) S T U V tail addresses
    encodeInj sameNonce pairing bp2 fits qKeys qIssue h s r keyBound issueBound
    walletBound signBound sourceBound ν point
  have t2 := registeredEvidenceAnnotatedSelectedReportRun_field_le base I v parsed req source
    schema choose pre wallet encode p valid (fun _ _ => check) S T U V fits
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound
  exact split.trans (add_le_add (add_le_add t0 (exc.trans (add_le_add t1 t2))) le_rfl)

end DeviceBinding.AnonymousEnrollment.Search
