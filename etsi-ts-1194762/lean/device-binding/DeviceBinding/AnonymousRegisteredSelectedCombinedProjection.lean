-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedSelectedRawRun
import DeviceBinding.AnonymousRegisteredCombinedReportAudit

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

theorem registeredEvidenceKeyedSelectedReportRun_unkeyed
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) :
    (fun z => ((Option.map Prod.snd z.1,z.2.1,z.2.2.1),z.2.2.2)) <$>
      registeredEvidenceKeyedSelectedReportRun base I v parsed req source schema choose pre
        wallet encode p valid check S T U V =
      registeredEvidenceCombinedReportAuditRun base I v parsed req source schema choose pre
        wallet encode p valid S T U V check := by
  simpa only [registeredEvidenceCombinedReportAuditRun] using
    (registeredEvidenceKeyedSelectedReportRun_unkeyed_raw base I v parsed req source
      schema choose pre wallet encode p valid check S T U V)

theorem registeredEvidenceAnnotatedSelectedReportRun_combined
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => ((Option.map (fun x => x.2.2) z.1,z.2.1,z.2.2.1),z.2.2.2)) <$>
      registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema choose
        pre wallet encode p valid check S T U V fitI =ᵈ
      registeredEvidenceCombinedReportAuditRun base I v parsed req source schema choose pre
        wallet encode p valid S T U V check := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_project base I v parsed req
    source schema choose pre wallet encode p valid check S T U V fitI).map
    (fun z => ((Option.map Prod.snd z.1,z.2.1,z.2.2.1),z.2.2.2))
  rw [registeredEvidenceKeyedSelectedReportRun_unkeyed base I v parsed req source schema
    choose pre wallet encode p valid check S T U V] at law
  simpa only [Functor.map_map,Function.comp_def,Option.map_map] using law

/-- The selected-report trace has exactly the T1/T2 report marginal of
the actual registered evidence execution. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_report
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    (fun z => (Option.map (fun x => x.2.2) z.1,z.2.1,z.2.2.1)) <$>
      registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema choose
        pre wallet encode p valid check S T U V fitI =ᵈ
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode
        p S T U V := by
  have law := (registeredEvidenceAnnotatedSelectedReportRun_combined base I v parsed req
    source schema choose pre wallet encode p valid check S T U V fitI).map Prod.fst
  have report := registeredEvidenceCombinedReportAuditRun_report base I v parsed req source
    schema choose pre wallet encode p valid S T U V check
  simpa only [Functor.map_map,Function.comp_def] using law.trans report

/-- T1 on the sampled-H selected-report trace has the existing exact
nonce and prior-read cross-term charge. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_prior_le
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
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
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid check S T U V fits)}[z.2.1 = true] ≤
      (qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal))) := by
  intro qPre qOriginal
  have law := (registeredEvidenceAnnotatedSelectedReportRun_report base I v parsed req
    source schema choose pre wallet encode p valid check S T U V fits).prEvent_eq
    (fun z => z.2.1 = true)
  rw [prEvent_map] at law
  rw [law]
  exact registeredEvidenceReportRun_prior_le base I v parsed req source schema choose pre
    wallet encode p S T U V tail addresses encodeInj sameNonce pairing bp2 fits
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point

/-- T2 on the sampled-H selected-report trace has the existing
public-SHA birthday charge for the actual registered run. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_field_le
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fits : limbs*base.transfer.reps ≤ 65536)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid check S T U V fits)}[z.2.2.1 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro Q
  have law := (registeredEvidenceAnnotatedSelectedReportRun_report base I v parsed req
    source schema choose pre wallet encode p valid check S T U V fits).prEvent_eq
    (fun z => z.2.2 = true)
  rw [prEvent_map] at law
  rw [law]
  exact registeredEvidenceReportRun_field_le base I v parsed req source schema choose pre
    wallet encode p S T U V qKeys qIssue h s r
    keyBound issueBound walletBound signBound sourceBound

/-- The selected detector on the same sampled-H T1/T2/T3 trace has the
encoded-nonce Qsel birthday bound. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_selected_le_encoded
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (qKeys qIssue h s r : Nat)
    (keysBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3+2*limbs+3*Fintype.card (Option (PARoles p))
    let Q := ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+passes*s+4*m
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source schema
      choose pre wallet encode p valid check S T U V fitI)}[z.2.2.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro reads passes m Q
  have law := (registeredEvidenceAnnotatedSelectedReportRun_combined base I v parsed req
    source schema choose pre wallet encode p valid check S T U V fitI).prEvent_eq
    (fun z => z.2 = true)
  rw [prEvent_map] at law
  rw [law]
  exact registeredEvidenceCombinedReportAuditRun_selected_le_encoded base I v parsed req
    source schema choose pre wallet encode p valid S T U V check qKeys qIssue h s r
    keysBound issueBound walletBound signBound sourceBound

end DeviceBinding.AnonymousEnrollment.Search
