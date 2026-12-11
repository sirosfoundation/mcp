-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredObservedResidualEvidence
import DeviceBinding.AnonymousRegisteredSelectedTraceDetector
import DeviceBinding.AnonymousRegisteredSelectedCombinedProjection
import DeviceBinding.AnonymousRegisteredIssuerResidualBound

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} (base : BbsEphRequest limbs N L)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ a : BlsG1, pairing a bp2 = 0 → a = 0)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => (base.issuerSetup bp2).issuerModel keyGen key sign
local notation "VR" => verifier base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "PT" => parsedTail base pairing bp2 keyGen key sign issuer point nondegenerate other plugins ok
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
variable {State Nonce : Type} [SampleableType Nonce]
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
local notation "E" => RegisteredEvidence schema base ((base.issuerSetup bp2).issuerModel keyGen key sign).PK Nonce honest controlled
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (K × E)) × Bool × Bool × Bool

/-- Every observed clean-case break lies in one of the five exact
same-output game event classes. -/
theorem registeredAnnotatedObservedBreak_eventUnion
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (run : ProbComp TraceOut) :
    let check := publicAdmission base pairing bp2 p valid
    let rel := fun z : TraceOut => registeredRelationEvidenceOutput base I VR schema encode
      p S T U V valid tomGT tomHT check (Option.map (fun x => x.2.2) z.1)
    Pr{let z ← run}[RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign
      issuer point nondegenerate other plugins ok schema encode p valid S T U V z.1] ≤
    Pr{let z ← run}[RegisteredAnnotatedIssuerWins base I VR schema encode p valid S T U V check z.1] +
    (Pr{let z ← run}[IsGenRel (allGens (VR).core.sg base.pedersen) (rel z).1] +
    (Pr{let z ← run}[IsGenRel [tomGT,tomHT] (rel z).2.1] +
    (Pr{let z ← run}[IsGenRel (allGens (VR).core.sg base.pedersen) (rel z).2.2] +
     Pr{let z ← run}[RegisteredAnnotatedSelectedBreak base I VR PT schema p valid S T U V check z]))) := by
  intro check rel
  let A := fun z : TraceOut =>
    RegisteredAnnotatedIssuerWins base I VR schema encode p valid S T U V check z.1
  let B := fun z : TraceOut => IsGenRel (allGens (VR).core.sg base.pedersen) (rel z).1
  let C := fun z : TraceOut => IsGenRel [tomGT,tomHT] (rel z).2.1
  let D := fun z : TraceOut => IsGenRel (allGens (VR).core.sg base.pedersen) (rel z).2.2
  let F := fun z : TraceOut =>
    RegisteredAnnotatedSelectedBreak base I VR PT schema p valid S T U V check z
  have pointwise (z : TraceOut)
      (bad : RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign issuer point
        nondegenerate other plugins ok schema encode p valid S T U V z.1) :
      A z ∨ B z ∨ C z ∨ D z ∨ F z := by
    simpa only [A,B,C,D,F,rel,check] using
      (registeredAnnotatedObservedBreak_cases_evidence base pairing bp2 keyGen key sign
        issuer point nondegenerate other plugins ok schema encode p valid S T U V z bad)
  have incl := prEvent_mono run _ _ pointwise
  have sum :=
    (prEvent_or_le run A (fun z => B z ∨ C z ∨ D z ∨ F z)).trans
      (add_le_add le_rfl
        ((prEvent_or_le run B (fun z => C z ∨ D z ∨ F z)).trans
          (add_le_add le_rfl
            ((prEvent_or_le run C (fun z => D z ∨ F z)).trans
              (add_le_add le_rfl (prEvent_or_le run D F))))))
  exact incl.trans (by simpa only [A,B,C,D,F] using sum)

variable (req : Profile → ((base.issuerSetup bp2).issuerModel keyGen key sign).PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → ((base.issuerSetup bp2).issuerModel keyGen key sign).PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : ((base.issuerSetup bp2).issuerModel keyGen key sign).PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

/-- The observed clean residual on the actual selected-report trace is
charged to T4–T8 plus the encoded-nonce T3 birthday term. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_observed_le_adv
    (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
    (fits : limbs*base.transfer.reps ≤ 65536)
    (qKeys qIssue h s r : Nat)
    (keysBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let check := publicAdmission base pairing bp2 p valid
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3+2*limbs+3*Fintype.card (Option (PARoles p))
    let Q := ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+passes*s+4*m
    Pr{let z ← (registeredEvidenceAnnotatedSelectedReportRun base I VR PT req source schema
      choose pre wallet encode p valid (fun _ _ => check) S T U V fits)}[
      RegisteredAnnotatedObservedBreak base pairing bp2 keyGen key sign issuer point
        nondegenerate other plugins ok schema encode p valid S T U V z.1] ≤
    (adv (forgeExp I (VR).core.sg
      (registeredIssuerForger base I VR PT req source schema choose pre wallet encode
        p S T U V valid check)) +
     adv (keyExp I
      (registeredIssuerKeyer base I VR PT req source schema choose pre wallet encode
        p S T U V valid check))) +
    (adv (relExp (allGens (VR).core.sg base.pedersen)
      (registeredGenRelater base I VR schema p S T U V PT req source choose pre wallet encode
        valid tomGT tomHT check)) +
    (adv (relExp [tomGT,tomHT]
      (registeredTomRelater base I VR schema p S T U V PT req source choose pre wallet encode
        valid tomGT tomHT check)) +
    (adv (relExp (allGens (VR).core.sg base.pedersen)
      (registeredPedersenRelater base I VR schema p S T U V PT req source choose pre wallet encode
        valid tomGT tomHT check)) +
     ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)))) := by
  intro check reads passes m Q
  let run := registeredEvidenceAnnotatedSelectedReportRun base I VR PT req source schema
    choose pre wallet encode p valid (fun _ _ => check) S T U V fits
  have events := registeredAnnotatedObservedBreak_eventUnion base pairing bp2 keyGen key sign
    issuer point nondegenerate other plugins ok schema encode p valid S T U V run
  have issuerBound := registeredEvidenceAnnotatedSelectedReportRun_issuerWins_le_adv
    base I VR PT req source schema choose pre wallet encode p valid
    (fun _ _ => check) check S T U V fits
  have genBound := registeredEvidenceAnnotatedSelectedReportRun_gen_le_adv
    base I VR PT req source schema choose pre wallet encode p S T U V valid
    tomGT tomHT check (fun _ _ => check) fits
  have tomBound := registeredEvidenceAnnotatedSelectedReportRun_tom_le_adv
    base I VR PT req source schema choose pre wallet encode p S T U V valid
    tomGT tomHT check (fun _ _ => check) fits
  have pedBound := registeredEvidenceAnnotatedSelectedReportRun_pedersen_le_adv
    base I VR PT req source schema choose pre wallet encode p S T U V valid
    tomGT tomHT check (fun _ _ => check) fits
  have selected := (registeredEvidenceAnnotatedSelectedReportRun_selected_le_flag
    base I VR PT schema encode p valid S T U V check req source choose pre wallet fits).trans
    (registeredEvidenceAnnotatedSelectedReportRun_selected_le_encoded
      base I VR PT req source schema choose pre wallet encode p valid
      (fun _ _ => check) S T U V fits qKeys qIssue h s r
      keysBound issueBound walletBound signBound sourceBound)
  exact events.trans (add_le_add issuerBound
    (add_le_add genBound (add_le_add tomBound (add_le_add pedBound selected))))

end DeviceBinding.AnonymousEnrollment.Search.Runtime
