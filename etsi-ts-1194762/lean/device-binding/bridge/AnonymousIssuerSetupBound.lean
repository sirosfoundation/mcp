-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousCheckedAccountability
import AnonymousIssuerSetup

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily Signing.ReplayAuxiliary
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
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
open RegisteredCurves

variable [SampleableType Nonce] {State : Type} {honest controlled : Nat}
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : family.issuerModel.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (req : Profile → family.issuerModel.PK → ByteArray → AnnexPresentationRequest)
variable (read : Profile → family.issuerModel.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option ByteArray))
local notation "full" => fullEnvelope base configs plan read
local notation "Row" => LayoutRow base × WalletLog honest

/-- Apply the unchanged accountability bound to a registered staged
source with an independently supplied finite issuer receipt. For the
actual sampled issuer, check provisioning against the receipt. At each
accepted original, require the ordinary export check and consistency of
the issuer and verifier SHA logs. The latter is a property of the supplied
execution histories, not an extra rejection step in the game. -/
theorem registeredAccountability_issuerReceipt_bound
    (valid : base.transfer.Valid) (binding : family.OriginalSourceBinding (profile := p) configs (primitives base family.pairing family.bp2 base.issuer))
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (inj : Function.Injective family.nonce)
    (nonceMap : ∀ (mode : Profile) pk n, (req mode pk (family.nonceBytes n)).nonce = family.nonceBytes n)
    (request : ∀ pk n, req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (cells : VerifierReadAlists)
    (provisioned : ∀ k ∈ support family.keyGen, family.issuerModel.pk k = issuer →
      IssuerReceipt.confirms cells (family.key k) = true)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emit : family.issuerModel.PK → ByteArray → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (staged : ∀ pk n wire, read p pk (family.nonceBytes n) wire =
      (registeredStagedAcl2Export (family.registration.atNonce (family.nonce n)) attrs wire
        (emit pk (family.nonceBytes n) wire)).readTarget DecodedOriginalExport.target)
    (bls : CommonEvidence.Value → Option BlsG1)
    (exported : family.issuerModel.PK → ByteArray → (ByteArray → BindingDigest) →
      (ByteArray → Prefix128) → ByteArray → CommonEvidence.Input)
    (checkedExports : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ∀ H sh (o : Row),
      OriginalRowReads base I VR PT req full p ctx.issuerKey (family.nonceBytes n) H sh o → o.1.original.accepted.isSome →
      ∀ msg, evalVerifierReads H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) = some msg →
        CommonEvidence.check bls binding ctx.issuerKey n
          (o.1.original.wire, publishedRowsAt plan H sh o.1.original.wire) H sh
          (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire)
          (exported ctx.issuerKey (family.nonceBytes n) H sh o.1.original.wire) = some msg ∧
        IssuerReceipt.sharesSha cells
          (verifierReadTrace H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire)) = true)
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
    let searchLoss := registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) * (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)
    let sg := (VR).core.sg
    Pr{let ret ← game}[∃ r, ret = some r ∧ r.failure base I] ≤ searchLoss +
      (Pr{let k ← family.keyGen}[family.issuerModel.pk k ≠ issuer]
      + ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) * (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal))))
      + ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)
      + ((Qsel * (Qsel - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹)
      + adv (forgeExp I sg (registeredIssuerForger base I VR PT req full schema choose pre wallet
          family.nonce p S T U V valid check))
      + adv (keyExp I (registeredIssuerKeyer base I VR PT req full schema choose pre wallet
          family.nonce p S T U V valid check))
      + adv (relExp (allGens sg base.pedersen)
          (registeredGenRelater base I VR schema p S T U V PT req full choose pre wallet
            family.nonce valid tomGT tomHT check))
      + adv (relExp [tomGT,tomHT]
          (registeredTomRelater base I VR schema p S T U V PT req full choose pre wallet
            family.nonce valid tomGT tomHT check))
      + adv (relExp (allGens sg base.pedersen)
          (registeredPedersenRelater base I VR schema p S T U V PT req full choose pre wallet
            family.nonce valid tomGT tomHT check))) +
      (advantage (returnedScanClient base I VR PT req full schema choose pre wallet family.nonce
        p valid S T U V check) +
        (replayPassCount p limbs S T U V * s) *
          (2 / ((p256Order - 9 : Nat) : ENNReal))) := by
  have installed := IssuerReceipt.installed family issuer point
  refine registeredAccountability_checkedEvidence_bound family issuer point other plugins ok
    p configs plan schema choose pre wallet req read valid binding S T U V fitI inj nonceMap request
    issuer.domain.val installed bls exported ?_ qKeys qIssue h s r ht hx hb hs keyBound issueBound
    walletBound signBound sourceBound ν mass indexes
  intro keys hk st hs' ctx n setup H sh o facts accepted msg hit
  obtain ⟨ordinary,shared⟩ := checkedExports keys hk st hs' ctx n setup H sh o facts accepted msg hit
  obtain ⟨⟨k,hk',draw,same⟩,selected,_,_⟩ :=
    anonymousSetup_checkedIssuer schema choose pre issuer point issuer.domain.val installed
      keys st hs' ctx n setup ordinary
  have acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
      verifierReadTrace H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) := by
    rw [staged] at hit ⊢
    exact anonymousStaged_issuerTrace _ _ _ _ hit
  have outcome := IssuerReceipt.guarded k cells draw (provisioned k hk' same) ordinary shared acquired
  have canonical : ctx.issuerKey.domain.val = issuer.domain.val := congrArg (fun key => key.domain.val) selected
  rw [canonical] at outcome
  exact outcome

end DeviceBinding.AnonymousEnrollment.Search.Runtime
