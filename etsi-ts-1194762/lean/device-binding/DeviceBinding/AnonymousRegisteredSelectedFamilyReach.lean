-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedSelectedReportRun
import DeviceBinding.AnonymousRegisteredExceptionEvents
import DeviceBinding.AnonymousRegisteredEvidencePrefix
import DeviceBinding.AnonymousRegisteredKeyedFamilyReach

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryTrials Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (schema : Schema L base.transfer.bx limbs)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest

/-- A successful report trace retains the same physical family and sampled H. -/
theorem registeredKeyedSelectedReportAnnotatedSuccess_family
    (keys : Fin honest → EnrollmentSecret)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k0 : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k0,ctx),n))
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool)
    (reached : z ∈ support (registeredKeyedSelectedReportAnnotatedSuccess base I v parsed req source
      schema choose pre wallet encode keys p valid (fun _ _ => check) S T U V fitI st seen k0 ctx n prepared))
    (H : ByteArray → BindingDigest) (k : I.K) (e : E)
    (outEq : z.1 = some (H,(k,e))) :
    k = k0 ∧
    ∃ (rows : List Row) (outside : ByteArray → BindingDigest)
      (x : PartnerCoins limbs base.transfer.reps T U V)
      (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
      (tab : Key honest → Reply)
      (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row),
      registeredEvidence base I schema p ctx n st.1.1.1.2 rows = some e ∧
      H = fillSHA (fun q => PrefixHashRead.shaAt q st.1.1.1.2)
        (originalPartnerTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside x) ∧
      family ∈ support (fixedTape.eagerTable (fun y =>
        signedPass (phaseTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside words y)
          tab (simulateQ (nativeAt shake) ((phase words y.2).wallet
            (registeredRow base I v parsed req source p ctx.issuerKey (encode n).val
              (wallet ctx.walletState n)))))) ∧
      rows = evalCollect (fun j => family (x,j))
        (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [] := by
  unfold registeredKeyedSelectedReportAnnotatedSuccess at reached
  rw [support_map] at reached
  obtain ⟨⟨H0,rows⟩,draw,rfl⟩ := reached
  cases hE : registeredEvidence base I schema p ctx n st.1.1.1.2 rows with
  | none => simp [hE] at outEq
  | some e0 =>
    simp only [hE,Option.map_some,Option.some.injEq] at outEq
    have H_eq : H0 = H := congrArg Prod.fst outEq
    have k_eq : k0 = k := congrArg (fun x => x.2.1) outEq
    have e_eq : e0 = e := congrArg (fun x => x.2.2) outEq
    subst H
    subst k
    subst e
    obtain ⟨outside,x,words,shake,tab,family,tableEq,supported,rowsEq⟩ :=
      annotatedRows_supportedFamily base I v parsed req source p keys ctx.issuerKey
        (encode n).val (wallet ctx.walletState n) st.1.1.2 st.1.2 st.1.1.1.2
        (Classical.choose (registeredKeyedStage_withSelectedReport base I v parsed req source
          schema choose pre wallet encode keys p valid (fun _ _ => check) S T U V fitI st seen k0 ctx n prepared))
        H0 rows draw
    exact ⟨rfl,rows,outside,x,words,shake,tab,family,hE,tableEq,supported,rowsEq⟩

/-- A successful full sampled-H report output has the exact physical family of its reached prefix. -/
theorem registeredEvidenceAnnotatedSelectedReportRun_family
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (z : Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool × Bool)
    (reached : z ∈ support (registeredEvidenceAnnotatedSelectedReportRun base I v parsed req source
      schema choose pre wallet encode p valid (fun _ _ => check) S T U V fitI))
    (H : ByteArray → BindingDigest) (k : I.K) (e : E)
    (outEq : z.1 = some (H,(k,e))) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
        (fun _ => none)),
        ∃ (ctx : Ctx) (n : Nonce) (rows : List Row)
          (outside : ByteArray → BindingDigest)
          (x : PartnerCoins limbs base.transfer.reps T U V)
          (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
          (tab : Key honest → Reply)
          (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row),
          st.1.1.1.1 = some ((k,ctx),n) ∧
          registeredEvidence base I schema p ctx n st.1.1.1.2 rows = some e ∧
          H = fillSHA (fun q => PrefixHashRead.shaAt q st.1.1.1.2)
            (originalPartnerTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside x) ∧
          family ∈ support (fixedTape.eagerTable (fun y =>
            signedPass (phaseTable (fun q => PrefixHashRead.shaAt q st.1.1.1.2) outside words y)
              tab (simulateQ (nativeAt shake) ((phase words y.2).wallet
                (registeredRow base I v parsed req source p ctx.issuerKey (encode n).val
                  (wallet ctx.walletState n)))))) ∧
          rows = evalCollect (fun j => family (x,j))
            (selectOriginal (rowCenter base) p S T U V) (passCount p limbs S T U V) 0 [] := by
  unfold registeredEvidenceAnnotatedSelectedReportRun at reached
  rw [mem_support_bind_iff] at reached
  obtain ⟨keys,keysHit,later⟩ := reached
  rw [mem_support_bind_iff] at later
  obtain ⟨st,stHit,hit⟩ := later
  simp only [dite_eq_left stHit] at hit
  unfold registeredEvidenceAnnotatedSelectedReportSuffix at hit
  split at hit
  · simp only [support_pure,Set.mem_singleton_iff] at hit
    subst z
    cases outEq
  · rename_i k0 ctx n prepared
    obtain ⟨keyEq,rows,outside,x,words,shake,tab,family,evidenceEq,tableEq,supported,rowsEq⟩ :=
      registeredKeyedSelectedReportAnnotatedSuccess_family base I schema p valid S T U V check v parsed req source
        choose pre wallet encode keys fitI st stHit k0 ctx n prepared z hit H k e outEq
    subst k
    exact ⟨keys,keysHit,st,stHit,ctx,n,rows,outside,x,words,shake,tab,family,
      prepared,evidenceEq,tableEq,supported,rowsEq⟩

end DeviceBinding.AnonymousEnrollment.Search
