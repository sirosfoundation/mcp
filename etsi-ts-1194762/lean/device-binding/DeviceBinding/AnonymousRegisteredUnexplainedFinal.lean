-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedFailureUnion
import DeviceBinding.AnonymousRegisteredSelectedResidualBound
import DeviceBinding.AnonymousRegisteredSelectedObservedCover
import DeviceBinding.AnonymousRegisteredSearchFinalRuntime

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily Signing.ReplayAuxiliary
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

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
local notation "TraceOut" => Option ((ByteArray → BindingDigest) × (K × RegisteredEvidence schema base (I).PK Nonce honest controlled)) × Bool × Bool × Bool

/-- Frozen Task 1 bound for unexplained completion on the actual registered
evidence run, with T0–T8 charged to their named same-run experiments. -/
theorem registeredUnexplained_le
    (valid : base.transfer.Valid) (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (inj : Function.Injective family.nonce)
    (nonceMap : ∀ (mode : Profile) pk n, (req mode pk (family.nonceBytes n)).nonce = family.nonceBytes n)
    (request : ∀ pk n, req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (domain : Nat) (installed : base.hashToScalar bbsDomainDst (configuredDomainPayload base) = some (domain : BLSScalar))
    (provision : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ∀ H sh (o : Row),
      OriginalRowReads base I VR PT req full p ctx.issuerKey (family.nonceBytes n) H sh o → o.1.original.accepted.isSome →
      (domain = bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))) ∧
      ∀ msg, evalVerifierReads H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) = some msg →
        Nonempty (OriginalAcceptedSource binding ctx.issuerKey n
          (o.1.original.wire,publishedRowsAt plan H sh o.1.original.wire) H sh msg))
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (full p pk (family.nonceBytes n) wire) (fun _ => True) r)
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν)
    (indexes : base.layout.layout.limbsSignedIndex = schema.deviceIndex) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    let reads := limbs*base.transfer.reps + 18 + nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3 + 2*limbs + 3*Fintype.card (Option (PARoles p))
    let Qsel := (qPre + (passes*(3*(h+2*r+reads+2)+s) + fieldRoleCount p*U)) + passes*s + 4*m
    let check := publicAdmission base family.pairing family.bp2 p valid
    let game := registeredAccountabilityGame base I VR PT req full schema choose pre wallet family.nonceBytes p valid S T U V (fun _ _ => check)
    let evidence := registeredEvidenceRun base I VR PT req full schema choose pre wallet family.nonce p S T U V
    let sg := (VR).core.sg
    let unexplainedForger := registeredIssuerForger base I VR PT req full schema choose pre wallet family.nonce p S T U V valid check
    let unexplainedKeyer := registeredIssuerKeyer base I VR PT req full schema choose pre wallet family.nonce p S T U V valid check
    let unexplainedRelater := registeredGenRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
    let unexplainedTomRelater := registeredTomRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
    let unexplainedPedersenRelater := registeredPedersenRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
    Pr{let z ← evidence}[completedButUnexplained base I VR schema family.nonce p valid S T U V check z] ≤
      Pr{let k ← family.keyGen}[(I).pk k ≠ issuer] +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) +
      ((Qsel * (Qsel - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) +
      adv (forgeExp I sg unexplainedForger) +
      adv (keyExp I unexplainedKeyer) +
      adv (relExp (allGens sg base.pedersen) unexplainedRelater) +
      adv (relExp [tomGT,tomHT] unexplainedTomRelater) +
      adv (relExp (allGens sg base.pedersen) unexplainedPedersenRelater) := by
  intro qPre qOriginal Q reads passes m Qsel check game evidence sg
    unexplainedForger unexplainedKeyer unexplainedRelater unexplainedTomRelater
    unexplainedPedersenRelater
  let residual := fun z : TraceOut =>
    RegisteredAnnotatedObservedBreak base family.pairing family.bp2 family.keyGen family.key
      family.sign issuer point family.nondegenerate other plugins ok schema family.nonce p valid
      S T U V z.1
  have cover : ∀ z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I VR PT req full
      schema choose pre wallet family.nonce p valid (fun _ _ => check) S T U V fitI),
      completedButUnexplained base I VR schema family.nonce p valid S T U V check
        (Option.map (fun x => x.2.2) z.1,fun _ => []) →
      (EvidenceIssuerMismatch base I schema issuer
        (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
       RegisteredAnnotatedException base I schema p S T U V check
         (z.1,z.2.1,z.2.2.1)) ∨ residual z := by
    intro z hz bad
    exact registeredEvidenceAnnotatedSelectedReportRun_observedCover family issuer point other
      plugins ok p configs plan schema choose pre wallet req read valid binding S T U V fitI
      nonceMap request domain installed provision indexes z hz bad
  have early := registeredEvidenceAnnotatedSelectedReportRun_numeric_union base I VR PT req full
    schema choose pre wallet family.nonce p S T U V valid check issuer
    (readDeviceTail base)
    (nativeCenterAddresses base family.pairing family.bp2 family.keyGen family.key family.sign
      issuer point family.nondegenerate other plugins ok req)
    inj nonceMap family.pairing family.bp2 fitI qKeys qIssue h s r
    keyBound issueBound walletBound signBound sourceBound ν mass residual cover
  have late := registeredEvidenceAnnotatedSelectedReportRun_observed_le_adv base family.pairing
    family.bp2 family.keyGen family.key family.sign issuer point family.nondegenerate other
    plugins ok schema family.nonce req full choose pre wallet p valid S T U V fitI
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound
  have both := early.trans (add_le_add le_rfl late)
  have qEq : qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+
      registeredFieldB0Extra p U = Q := rfl
  have qselEq : ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+
      passes*s+4*m = Qsel := rfl
  rw [qEq,qselEq] at both
  let T0 : ENNReal := Pr{let k ← family.keyGen}[(I).pk k ≠ issuer]
  let T1 : ENNReal := (qPre : ENNReal) * ν +
    ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
      (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))
  let T2 : ENNReal := ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)
  let T3 : ENNReal := ((Qsel*(Qsel-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹)
  let T4 : ENNReal := adv (forgeExp I sg unexplainedForger)
  let T5 : ENNReal := adv (keyExp I unexplainedKeyer)
  let T6 : ENNReal := adv (relExp (allGens sg base.pedersen) unexplainedRelater)
  let T7 : ENNReal := adv (relExp [tomGT,tomHT] unexplainedTomRelater)
  let T8 : ENNReal := adv (relExp (allGens sg base.pedersen) unexplainedPedersenRelater)
  change _ ≤ (T0 + (T1 + T2)) + ((T4 + T5) + (T6 + (T7 + (T8 + T3)))) at both
  change _ ≤ ((((((((T0 + T1) + T2) + T3) + T4) + T5) + T6) + T7) + T8)
  exact both.trans (le_of_eq (by ac_rfl))

end DeviceBinding.AnonymousEnrollment.Search.Runtime
