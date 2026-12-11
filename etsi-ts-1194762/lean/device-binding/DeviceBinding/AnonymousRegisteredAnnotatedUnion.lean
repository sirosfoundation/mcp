-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAnnotatedFailureTransport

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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool

/-- A pointwise same-run cover reduces the frozen unexplained probability to
T0, the sampled-table T1/T2 exception, and a residual event. This lemma
leaves the clean-case pointwise cover explicit for its separate proof. -/
theorem registeredEvidenceAnnotatedReportRun_union
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (issuer : I.PK) (fits : limbs*base.transfer.reps ≤ 65536)
    (residual : TraceOut → Prop)
    (cover : ∀ z ∈ support (registeredEvidenceAnnotatedReportRun base I v parsed req source
      schema choose pre wallet encode p S T U V fits),
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => []) →
      (EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
       RegisteredAnnotatedException base I schema p S T U V check z) ∨ residual z) :
    Pr{let z ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      completedButUnexplained base I v schema encode p valid S T U V check z] ≤
    (Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => [])] +
     Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      RegisteredAnnotatedException base I schema p S T U V check z]) +
    Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      residual z] := by
  rw [← registeredEvidenceAnnotatedReportRun_unexplained_eq base I v parsed req source schema
    choose pre wallet encode p S T U V valid check fits]
  let run := registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre
    wallet encode p S T U V fits
  exact (prEvent_mono_of_support run _ _ (fun z hz bad => cover z hz bad)).trans
    ((prEvent_or_le run _ _).trans
      (add_le_add (prEvent_or_le run _ _) le_rfl))


/-- Conditional numeric union for the approved T0/T1/T2 charges. The two
remaining inputs are the pointwise clean-case cover and its residual game
bound, to be supplied by the separate T3 through T8 reductions. -/
theorem registeredEvidenceAnnotatedReportRun_numeric_union
    (p : Profile) (S T U V : Nat) (valid : base.transfer.Valid)
    (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (issuer : I.PK)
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
    (residual : TraceOut → Prop) (β : ENNReal)
    (cover : ∀ z ∈ support (registeredEvidenceAnnotatedReportRun base I v parsed req source
      schema choose pre wallet encode p S T U V fits),
      completedButUnexplained base I v schema encode p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => []) →
      (EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
       RegisteredAnnotatedException base I schema p S T U V check z) ∨ residual z)
    (residualBound : Pr{let z ← registeredEvidenceAnnotatedReportRun base I v parsed req source schema choose pre wallet encode p S T U V fits}[
      residual z] ≤ β) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      completedButUnexplained base I v schema encode p valid S T U V check z] ≤
    (Pr{let k ← I.keyGen}[I.pk k ≠ issuer] +
      (((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      (((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)))) + β := by
  intro qPre qOriginal Q
  have split := registeredEvidenceAnnotatedReportRun_union base I v parsed req source schema
    choose pre wallet encode p S T U V valid check issuer fits residual cover
  have t0 := registeredEvidenceAnnotatedReportRun_issuerMismatch_le base I v parsed req source
    schema choose pre wallet encode p S T U V issuer fits
  have exc := registeredEvidenceAnnotatedReportRun_exception_le base I schema p S T U V check
    v parsed req source choose pre wallet encode tail addresses encodeInj sameNonce pairing bp2
    fits qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point
  exact split.trans (add_le_add (add_le_add t0 exc) residualBound)

end DeviceBinding.AnonymousEnrollment.Search
