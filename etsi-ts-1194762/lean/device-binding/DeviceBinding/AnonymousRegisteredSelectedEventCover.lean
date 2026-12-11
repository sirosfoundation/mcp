-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredObservedResidualEvidence
import DeviceBinding.AnonymousRegisteredSelectedPointwiseCover
import DeviceBinding.AnonymousRegisteredSelectedFamilyReach
import DeviceBinding.AnonymousRegisteredKeyedAcceptedCenter

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily Signing.ReplayAuxiliary
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {L limbs N : Nat} {base : BbsEphRequest limbs N L} {template : AnnexPresentationRequest}
variable {Nonce K GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (family : ConfiguredRawFamily base template Nonce K GT)
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup family.bp2)) (point : issuer.point = base.issuer)
variable (other : Fin 2 → ScalarVerifierPort (SelectedOutput base))
variable (plugins : (i : Fin 2) → ScalarPluginPort (other i) base.pedersen)
variable (ok : SelectedOutput base → Bool)
local notation "I" => family.issuerModel
local notation "VR" => verifier base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
local notation "PT" => parsedTail base family.pairing family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other plugins ok
variable (p : Profile)
variable (configs : List FullEnvelopeCredentialConfig)
variable (plan : ByteArray → List (List ByteArray))
variable {Bls Tom E2 SourceGT : Type}
variable {fixed : OriginalSourceInterpretation Bls Tom E2 SourceGT GT L}
variable [SampleableType Nonce] {State : Type} {honest controlled : Nat}
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : family.issuerModel.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
variable (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
local notation "full" => fullEnvelope base configs plan read
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Ctx" => PublicPrefix schema (I).PK BlsG1 State honest controlled
local notation "E" => RegisteredEvidence schema base (I).PK Nonce honest controlled
local notation "KStage" => ((Option (((I).K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × ((I).K × E)) × Bool × Bool × Bool

/-- The actual selected-report output has a pointwise T0–T8 event cover. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_eventCover
    (valid : base.transfer.Valid)
    (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (nonceMap : ∀ (mode : Profile) pk n, (req mode pk (family.nonceBytes n)).nonce = family.nonceBytes n)
    (request : ∀ pk n, req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (domain : Nat)
    (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (provision : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ∀ H sh (o : Row),
      OriginalRowReads base I VR PT req full p ctx.issuerKey (family.nonceBytes n) H sh o → o.1.original.accepted.isSome →
      (domain = bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))) ∧
      ∀ msg, evalVerifierReads H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) = some msg →
        Nonempty (OriginalAcceptedSource binding ctx.issuerKey n
          (o.1.original.wire,publishedRowsAt plan H sh o.1.original.wire) H sh msg))
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex)
    (z : TraceOut)
    (reached : z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I VR PT req full
      schema choose pre wallet family.nonce p valid
      (fun _ _ => publicAdmission base family.pairing family.bp2 p valid) S T U V fitI))
    (bad : completedButUnexplained base I VR schema family.nonce p valid S T U V
      (publicAdmission base family.pairing family.bp2 p valid)
      (Option.map (fun x => x.2.2) z.1,fun _ => [])) :
    let check := publicAdmission base family.pairing family.bp2 p valid
    let rel := registeredRelationEvidenceOutput base I VR schema family.nonce p S T U V
      valid tomGT tomHT check (Option.map (fun x => x.2.2) z.1)
    (EvidenceIssuerMismatch base I schema issuer
      (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
     RegisteredSelectedReportException family p schema valid S T U V z) ∨
    (RegisteredAnnotatedIssuerWins base I VR schema family.nonce p valid S T U V check z.1 ∨
     IsGenRel (allGens (VR).core.sg base.pedersen) rel.1 ∨
     IsGenRel [tomGT,tomHT] rel.2.1 ∨
     IsGenRel (allGens (VR).core.sg base.pedersen) rel.2.2 ∨
     RegisteredAnnotatedSelectedBreak base I VR PT schema p valid S T U V check z) := by
  intro check rel
  have covered := registeredEvidenceAnnotatedSelectedReportRun_observedCover
    family issuer point other plugins ok p configs plan schema choose pre wallet req read
    valid binding S T U V fitI nonceMap request domain installed provision indexes z reached bad
  rcases covered with first | residual
  · exact Or.inl first
  · exact Or.inr (registeredAnnotatedObservedBreak_cases_evidence base family.pairing
      family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate
      other plugins ok schema family.nonce p valid S T U V z residual)

end DeviceBinding.AnonymousEnrollment.Search.Runtime
