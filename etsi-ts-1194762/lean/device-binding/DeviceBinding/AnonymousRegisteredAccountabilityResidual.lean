-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAcceptedSearchBound
import DeviceBinding.AnonymousRegisteredFailureSplit

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily Signing.ReplayAuxiliary
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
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

/-- Partial authentication bound for the actual anonymous wallet. After
paying the explicit physical search allowance, two probabilities remain on
the same execution: a complete search without a valid certificate, and a
complete search whose recovered honest device has no original signing record
for the exact message. Neither residual is assumed negligible here. -/
theorem registeredAccountability_residual_bound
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
    (ν : ENNReal) (mass : ∀ n : Nonce, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    let check := publicAdmission base family.pairing family.bp2 p valid
    let game := registeredAccountabilityGame base I VR PT req full schema choose pre wallet family.nonceBytes p valid S T U V (fun _ _ => check)
    let evidence := registeredEvidenceRun base I VR PT req full schema choose pre wallet family.nonce p S T U V
    let searchLoss := registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) * (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)
    Pr{let ret ← game}[∃ r, ret = some r ∧ r.failure base I] ≤ searchLoss +
      Pr{let z ← evidence}[completedButUnexplained base I VR schema family.nonce p valid S T U V check z] +
      Pr{let z ← evidence}[completedHonestFresh base I VR schema family.nonce p valid S T U V check z] := by
  intro qPre qOriginal Q check game evidence searchLoss
  apply registeredFailure_le_search_and_residual base I VR PT req full schema choose pre wallet family.nonce
    p valid S T U V check searchLoss
  exact acceptedOriginal_missingPartners_le family issuer point other plugins ok p configs plan schema choose pre wallet req read
    valid binding (fun _ => []) S T U V fitI inj nonceMap request domain installed provision qKeys qIssue h s r ht hx hb hs
    keyBound issueBound walletBound signBound sourceBound ν mass

end DeviceBinding.AnonymousEnrollment.Search.Runtime
