-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredNonexceptionPublicBreak
import DeviceBinding.AnonymousRegisteredAnnotatedException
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

/-- Search exception at the actual H/evidence projection of a selected-report trace. -/
def RegisteredSelectedReportException (valid : base.transfer.Valid) (S T U V : Nat)
    (z : TraceOut) : Prop :=
  RegisteredAnnotatedException base I schema p S T U V
    (publicAdmission base family.pairing family.bp2 p valid) (z.1,z.2.1,z.2.2.1)

/-- On each actual sampled-H selected-report output, unexplained completion is T0, a
same-H search exception, or a public selected game win. The selected-hash
branch remains a named residual until its audit trace is coupled. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_publicCover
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
    (EvidenceIssuerMismatch base I schema issuer
      (Option.map (fun x => x.2.2) z.1,fun _ => []) ∨
     RegisteredSelectedReportException family p schema valid S T U V z) ∨
    RegisteredAnnotatedPublicBreak base I VR PT schema family.nonce p valid S T U V
      (publicAdmission base family.pairing family.bp2 p valid) z.1 := by
  obtain ⟨e0,some0,complete,miss⟩ := bad
  cases hz : z.1 with
  | none => simp only [hz, Option.map_none] at some0; cases some0
  | some pair =>
    rcases pair with ⟨H,k,e⟩
    have eEq : e = e0 := by simpa only [hz, Option.map_some, Option.some.injEq] using some0
    subst e0
    have same : z.1 = some (H,(k,e)) := hz
    obtain ⟨keys,keysHit,st,stHit,ctx,n,rows,outside,x,words,shake,tab,physical,
      prepared,evidenceEq,tableEq,supported,rowsEq⟩ :=
      registeredEvidenceAnnotatedSelectedReportRun_family base I schema p valid S T U V
        (publicAdmission base family.pairing family.bp2 p valid) VR PT req full
        choose pre wallet family.nonce fitI z reached H k e same
    have ePrefix := registeredEvidence_prefix base I schema p ctx n st.1.1.1.2 rows e evidenceEq
    have keyEq : ctx.issuerKey = (I).pk k :=
      registeredSearchSetupRawKeyed_issuer base I schema choose pre keys st stHit k ctx n prepared
    have eIssuer : e.original.issuerKey = (I).pk k := ePrefix.2.1.trans keyEq
    by_cases mismatched : (I).pk k ≠ issuer
    · left
      left
      refine ⟨e.original, ?_, ?_⟩
      · simp only [Option.map_some]
      · rw [eIssuer]; exact mismatched
    · have honestIssuer : issuer = (I).pk k := by by_contra h; exact mismatched (Ne.symm h)
      have prefixIssuer : ctx.issuerKey = issuer := keyEq.trans honestIssuer.symm
      have domains := registeredSearchSetupRawKeyed_domains base I schema choose pre
        keys st stHit k ctx n prepared
      have issuerDomain : ctx.domain = issuer.domain := by
        change ctx.domain = (I).dom issuer
        simpa only [← honestIssuer] using domains.1
      have byteDomains := registeredKeyedEvidence_byteOriginal_domains base I schema p ctx n
        st.1.1.1.2 choose pre keys st stHit k prepared rows e family.nonceBytes evidenceEq
      have eRows := registeredEvidence_some_rows base I schema p ctx n st.1.1.1.2 rows e evidenceEq
      have oldPhysical : rows.getLast? = some (physical (x,.inl ())) := by
        rw [rowsEq]
        exact registeredSchedule_oldest p (fun j => physical (x,j)) (rowCenter base)
      obtain ⟨old,oldEq,oldAccept⟩ :=
        registeredEvidence_oldestAccepted base I schema p ctx n st.1.1.1.2 rows e evidenceEq
      have oldIsPhysical : old = physical (x,.inl ()) := by
        apply Option.some.inj
        calc
          some old = e.rows.getLast? := oldEq.symm
          _ = rows.getLast? := congrArg List.getLast? eRows
          _ = some (physical (x,.inl ())) := oldPhysical
      have physicalAccept : (physical (x,.inl ())).1.original.accepted.isSome := by
        rw [← oldIsPhysical, oldAccept]
        exact miss.1
      obtain ⟨c,a,center,parsedObs,admit⟩ := keyedPhysical_oldestSearchCenter
        family issuer point other plugins ok p configs plan schema choose pre wallet req read
        valid binding S T U V keys keysHit st stHit k ctx n prepared H outside x words shake tab
        physical tableEq supported physicalAccept request domain installed provision
      by_cases clear : ¬ rowsSearchExceptional base p
          (publicAdmission base family.pairing family.bp2 p valid)
          (PrefixHashRead.shakeRootAt st.1.1.1.2)
          (fun q => PrefixHashRead.shaAt q st.1.1.1.2) H rows S T U V
      · right
        simpa only [hz, ConfiguredRawFamily.issuerModel] using
          (nonexception_center_publicBreak base family.pairing family.bp2
          family.keyGen family.key family.sign issuer point family.nondegenerate
          other plugins ok schema wallet family.nonce req full p valid S T U V fitI
          ctx n st.1.1.1.2 H outside x words shake tab physical rows e k c a z.1
          (nonceMap p ctx.issuerKey n) issuerDomain indexes honestIssuer prefixIssuer
          supported tableEq rowsEq evidenceEq center parsedObs admit clear complete miss
          byteDomains.1 byteDomains.2 same)
      · left
        right
        change RegisteredAnnotatedException base I schema p S T U V
          (publicAdmission base family.pairing family.bp2 p valid)
          (z.1,z.2.1,z.2.2.1)
        refine ⟨H,k,e,same,?_⟩
        have readsEq : e.preNonceReads = st.1.1.1.2 := ePrefix.2.2.2.2
        simpa only [eRows,readsEq] using (not_not.mp clear)

end DeviceBinding.AnonymousEnrollment.Search.Runtime
