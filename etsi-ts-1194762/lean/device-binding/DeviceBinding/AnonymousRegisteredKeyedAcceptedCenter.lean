-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedFamilyReads
import DeviceBinding.AnonymousRegisteredAcceptedCenter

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
local notation "Ctx" => PublicPrefix schema family.issuerModel.PK BlsG1 State honest controlled
local notation "KStage" => ((Option ((family.issuerModel.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest

/-- The frozen provision premise gives an admitted oldest center on the
same reached keyed prefix and sampled physical family. -/
theorem keyedPhysical_oldestSearchCenter
    (valid : base.transfer.Valid) (binding : family.OriginalSourceBinding (profile := p) configs fixed)
    (S T U V : Nat) (keys : Fin honest → EnrollmentSecret)
    (keysHit : keys ∈ support (sampleHonestKeys honest))
    (st : KStage × SharedShaXmd.Cache)
    (stHit : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none)))
    (k : family.issuerModel.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n))
    (H outside : ByteArray → BindingDigest)
    (x : PartnerCoins limbs base.transfer.reps T U V)
    (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
    (tab : Key honest → Reply)
    (physical : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row)
    (tableEq : H = fillSHA (fun q => PrefixHashRead.shaAt q st.1.1.1.2)
      (originalPartnerTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside x))
    (supported : physical ∈ support (fixedTape.eagerTable (fun y =>
      signedPass (phaseTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside words y)
        tab (simulateQ (nativeAt shake) ((phase words y.2).wallet
          (registeredRow base I VR PT req full p ctx.issuerKey (family.nonceBytes n)
            (wallet ctx.walletState n)))))))
    (accepted : (physical (x,.inl ())).1.original.accepted.isSome)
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
          (o.1.original.wire,publishedRowsAt plan H sh o.1.original.wire) H sh msg)) :
    ∃ c a, rowCenter base (physical (x,.inl ())) = some c ∧
      (physical (x,.inl ())).1.parsed = some a ∧
      publicAdmission base family.pairing family.bp2 p valid a = true := by
  have ordinaryHit := registeredSearchSetupRawKeyed_reachedProject base I schema choose pre keys st stHit
  have ordinaryPrepared : (forgetKeyStage base I schema st.1).1.1.1 = some (ctx,n) := by
    simp [forgetKeyStage,forgetKeyCaptured,prepared]
  obtain ⟨sh,facts⟩ := Search.supportedFamily_oldestReads base I VR PT req full schema wallet family.nonce
    p S T U V ctx n st.1.1.1.2 H outside x words shake tab physical tableEq supported
  obtain ⟨domainRead,sourceProj⟩ := provision keys keysHit
    (forgetKeyStage base I schema st.1,st.2) ordinaryHit ctx n ordinaryPrepared
    H sh (physical (x,.inl ())) facts accepted
  exact retainedOriginal_isSearchCenter family issuer point other plugins ok p n ctx.issuerKey configs plan binding req read
    valid domain installed H sh (physical (x,.inl ())) domainRead (request ctx.issuerKey n)
    sourceProj facts.original facts.parsedResult facts.center accepted

end DeviceBinding.AnonymousEnrollment.Search.Runtime
