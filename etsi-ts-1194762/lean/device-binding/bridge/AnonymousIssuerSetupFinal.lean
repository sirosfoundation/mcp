-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerSetupSupport
import DeviceBinding.AnonymousRegisteredFinalAccountability

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily Signing.ReplayAuxiliary
set_option quotPrecheck false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L} {template : AnnexPresentationRequest}
variable {Nonce K GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
section Retained
variable {State : Type} {honest controlled : Nat}
variable [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead
local notation "KStage" => (KCaptured × LocalShakeCache) × Logs honest

/-- The selected-report prefix retains the very key sampled by issuance.
No injectivity of the public representation is needed. -/
theorem IssuerReceipt.retained_key_sampled (keys : Fin honest → EnrollmentSecret)
    (st : KStage × Cache)
    (seen : st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
      (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) : k ∈ support I.keyGen := by
  let pub := honestPublicKey ∘ keys
  have raw : st.1 ∈ support (registeredSearchSetupRawKeyed base I schema choose pre keys) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [runPublic] using seen)
  have ports : st.1.1 ∈ support (registeredPrefixPortsKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ_run _ _ _ (by simpa only [registeredSearchSetupRawKeyed, MultiUser.run] using raw)
  have stage : st.1.1.1 ∈ support (registeredSetupKeyedRecorded base I schema choose pre (Nonce := Nonce) pub) :=
    reached_of_simulateQ _ _ (reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ ports))
  rw [registeredSetupKeyedRecorded,mem_support_bind_iff] at stage
  obtain ⟨⟨prepared',reads⟩,prefixSeen,after⟩ := stage
  have live : some (k,ctx) ∈ support (publicPrefixKeyed I schema choose pre pub) := by
    cases prepared' with
    | none =>
      simp only [support_pure, Set.mem_singleton_iff] at after
      have same := congrArg Prod.fst after
      rw [prepared] at same
      cases same
    | some pair =>
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at after
      obtain ⟨_,_,done⟩ := after
      have same := congrArg Prod.fst done
      rw [prepared] at same
      have equal : (k,ctx) = pair := (Prod.mk.inj (Option.some.inj same)).1
      subst pair
      rw [← recordPrefix_forget (publicPrefixKeyed I schema choose pre pub),support_map]
      exact ⟨(some (k,ctx),reads),prefixSeen,rfl⟩
  rw [publicPrefixKeyed, mem_support_bind_iff] at live
  obtain ⟨ck,_,after⟩ := live
  cases hreg : register pub ck with
  | none => simp [hreg] at after
  | some registry =>
    simp only [hreg, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at after
    obtain ⟨key,keySeen,⟨state,issued⟩,_,done⟩ := after
    have same : k = key := (Prod.mk.inj done).1
    rw [same]
    exact mem_support_of_mem_support_liftComp MixedPublicReads _ _ keySeen

end Retained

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
open RegisteredCurves CommonEvidence
open scoped Classical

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

/-- The existing accountability inequality with ordinary checked evidence
and a finite setup check on the pre-nonce replies, restricted to sampled
registered keys. No conditioning or extra verifier gate is used. Both
the search and selected-report branches derive table agreement from
the physical replay. The model does not itself enforce the setup check. -/
theorem registeredAccountability_capturedIssuer_bound
    (valid : base.transfer.Valid) (binding : family.OriginalSourceBinding (profile := p) configs
      (primitives base family.pairing family.bp2 base.issuer))
    (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (inj : Function.Injective family.nonce)
    (nonceMap : ∀ (mode : Profile) pk n, (req mode pk (family.nonceBytes n)).nonce = family.nonceBytes n)
    (request : ∀ pk n, req p pk (family.nonceBytes n) = template.atNonce (family.nonce n))
    (provisioned : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys
        (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ctx.issuerKey = issuer →
      ∀ k ∈ support family.keyGen, ctx.issuerKey = family.issuerModel.pk k →
      ∃ cells, IssuerReceipt.capture base st.1.1.1.2 = some cells ∧ IssuerReceipt.confirms cells (family.key k) = true)
    (attrs : List RegisteredSourceDeviceAttribute)
    (emit : family.issuerModel.PK → ByteArray → ByteArray → VerifierReadAlists → Acl2ExportValue)
    (staged : ∀ pk n wire, read p pk (family.nonceBytes n) wire =
      (registeredStagedAcl2Export (family.registration.atNonce (family.nonce n)) attrs wire
        (emit pk (family.nonceBytes n) wire)).readTarget DecodedOriginalExport.target)
    (bls : CommonEvidence.Value → Option BlsG1)
    (checked : ∀ keys ∈ support (sampleHonestKeys honest),
      ∀ st ∈ support (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys
        (fun _ => [])) (fun _ => none)),
      ∀ ctx n, st.1.1.1.1 = some (ctx,n) → ∀ H sh (o : Row), IssuerReceipt.Preserved st.1.1.1.2 H →
      OriginalRowReads base I VR PT req full p ctx.issuerKey (family.nonceBytes n) H sh o → o.1.original.accepted.isSome →
      ∀ msg, evalVerifierReads H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) = some msg →
      ∃ input, CommonEvidence.check bls binding ctx.issuerKey n
        (o.1.original.wire, publishedRowsAt plan H sh o.1.original.wire) H sh
        (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) input = some msg)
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
    let _evidence := registeredEvidenceRun base I VR PT req full schema choose pre wallet family.nonce p S T U V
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
  intro qPre qOriginal Q reads passes m Qsel check game _evidence searchLoss sg
  have missing := acceptedOriginal_capturedIssuer_missingPartners_le family issuer point other plugins ok
    p configs plan schema choose pre wallet req read valid binding S T U V fitI inj nonceMap request
    provisioned attrs emit staged bls checked qKeys qIssue h s r ht hx hb hs keyBound issueBound
    walletBound signBound sourceBound ν mass
  have before := registeredFailure_le_search_and_residual base I VR PT req full schema choose pre wallet
    family.nonce p valid S T U V check searchLoss missing
  have fresh := registeredHonestFresh_returnedScan_bound base I VR PT req full schema
    choose pre wallet family.nonce p valid S T U V check s signBound
  have honestBound := before.trans (add_le_add le_rfl fresh)
  -- The selected-report branch keeps the keyed prefix. Recover the same
  -- three SHA cells here, before applying the existing probability bounds.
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
    intro z reached bad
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
        have ordinaryHit := registeredSearchSetupRawKeyed_reachedProject base I schema choose pre keys st stHit
        have ordinaryPrepared : (forgetKeyStage base I schema st.1).1.1.1 = some (ctx,n) := by
          simp [forgetKeyStage,forgetKeyCaptured,prepared]
        obtain ⟨sh,facts⟩ := Search.supportedFamily_oldestReads base I VR PT req full schema wallet family.nonce
          p S T U V ctx n st.1.1.1.2 H outside x words shake tab physical tableEq supported
        let o := physical (x,.inl ())
        let initial := (forgetKeyStage base I schema st.1,st.2)
        have kept : IssuerReceipt.Preserved initial.1.1.1.2 H := by
          rw [tableEq]
          exact IssuerReceipt.preserved_fill _ _
        obtain ⟨msg,hit⟩ := anonymousOriginal_readTarget family issuer point other plugins ok
          p n ctx.issuerKey configs plan req read H sh o facts physicalAccept
        obtain ⟨input,ordinary⟩ := checked keys keysHit initial ordinaryHit ctx n ordinaryPrepared
          H sh o kept facts physicalAccept msg hit
        have installed := IssuerReceipt.installed family issuer point
        have sampled := IssuerReceipt.retained_key_sampled base I schema choose pre keys st stHit k ctx n prepared
        obtain ⟨cells,captured,confirmed⟩ := provisioned keys keysHit initial ordinaryHit ctx n
          ordinaryPrepared prefixIssuer k sampled keyEq
        have shared := IssuerReceipt.sharesSha_of_capture captured kept sh
          (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire)
        have acquired : fixedSourceXmdReadTrace H (bytes (configuredDomainPayload base)) issuerDomainTag ⊆
            verifierReadTrace H sh (read p ctx.issuerKey (family.nonceBytes n) o.1.original.wire) := by
          rw [staged] at hit ⊢
          exact anonymousStaged_issuerTrace _ _ _ _ hit
        have guarded := IssuerReceipt.guarded k cells keyEq confirmed ordinary shared acquired
        have canonical : ctx.issuerKey.domain.val = issuer.domain.val := congrArg (fun key => key.domain.val) prefixIssuer
        rw [canonical] at guarded
        obtain ⟨domainRead,_,_,sourceProj⟩ := CommonEvidence.checkWithDomain_source guarded
        obtain ⟨c,a,center,parsedObs,admittedCenter⟩ := retainedOriginal_isSearchCenter family issuer point other
          plugins ok p n ctx.issuerKey configs plan binding req read valid issuer.domain.val installed H sh o
          domainRead (request ctx.issuerKey n) (by
            intro target htarget
            cases Option.some.inj (htarget.symm.trans hit)
            exact sourceProj) facts.original facts.parsedResult facts.center physicalAccept
        by_cases clear : ¬ rowsSearchExceptional base p
            (publicAdmission base family.pairing family.bp2 p valid)
            (PrefixHashRead.shakeRootAt st.1.1.1.2)
            (fun q => PrefixHashRead.shaAt q st.1.1.1.2) H rows S T U V
        · right
          simpa only [residual, hz, ConfiguredRawFamily.issuerModel] using
            (nonexception_center_observedBreak base family.pairing family.bp2
            family.keyGen family.key family.sign issuer point family.nondegenerate
            other plugins ok schema wallet family.nonce req full p valid S T U V fitI
            ctx n st.1.1.1.2 H outside x words shake tab physical rows e k c a z.1
            (nonceMap p ctx.issuerKey n) issuerDomain indexes honestIssuer prefixIssuer
            supported tableEq rowsEq evidenceEq center parsedObs admittedCenter clear complete miss
            byteDomains.1 byteDomains.2 same)
        · left
          right
          refine ⟨H,k,e,rfl,?_⟩
          have readsEq : e.preNonceReads = st.1.1.1.2 := ePrefix.2.2.2.2
          simpa only [eRows,readsEq] using (not_not.mp clear)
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
  let unexplainedForger := registeredIssuerForger base I VR PT req full schema choose pre wallet family.nonce p S T U V valid check
  let unexplainedKeyer := registeredIssuerKeyer base I VR PT req full schema choose pre wallet family.nonce p S T U V valid check
  let unexplainedRelater := registeredGenRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
  let unexplainedTomRelater := registeredTomRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
  let unexplainedPedersenRelater := registeredPedersenRelater base I VR schema p S T U V PT req full choose pre wallet family.nonce valid tomGT tomHT check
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
  have adjusted := both.trans (le_of_eq (show _ = ((((((((T0 + T1) + T2) + T3) + T4) + T5) + T6) + T7) + T8)
    from by ac_rfl))
  exact honestBound.trans (add_le_add_left (add_le_add_right adjusted searchLoss) _)

end DeviceBinding.AnonymousEnrollment.Search.Runtime
