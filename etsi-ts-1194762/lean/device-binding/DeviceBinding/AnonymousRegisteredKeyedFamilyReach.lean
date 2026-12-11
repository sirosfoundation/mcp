-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedPrefixReach
import DeviceBinding.AnonymousSearchReturnedFamily

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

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

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead
local notation "KStage" => (KCaptured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest

/-- A successful keyed evidence output has a physical family witness under
its sampled public SHA table and the issuer key used by its reached prefix. -/
theorem registeredEvidenceKeyedRun_supportedFamily (p : Profile) (S T U V : Nat)
    (fitI : limbs*base.transfer.reps ≤ 65536)
    (k : I.K) (e : RegisteredEvidence schema base I.PK Nonce honest controlled)
    (hit : some (k,e) ∈ support
      (registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V)) :
    ∃ keys ∈ support (sampleHonestKeys honest),
      ∃ st ∈ support (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys)
        (fun _ => none)),
        ∃ (ctx : Ctx) (n : Nonce) (rows : List Row)
          (H outside : ByteArray → BindingDigest)
          (x : PartnerCoins limbs base.transfer.reps T U V)
          (words : Fin S → Prefix128) (shake : ByteArray → Prefix128)
          (tab : Key honest → Reply)
          (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → Row),
          st.1.1.1.1 = some ((k,ctx),n) ∧
          ctx.issuerKey = I.pk k ∧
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
  obtain ⟨keys,keysHit,st,stHit,ctx,n,rows,ks,H,prep,evidenceEq,annotatedHit⟩ :=
    registeredEvidenceKeyedRun_annotatedReach base I v parsed req source schema choose pre wallet encode
      p S T U V fitI k e hit
  have issuerEq := registeredSearchSetupRawKeyed_issuer base I schema choose pre keys st stHit
    k ctx n prep
  obtain ⟨outside,x,words,shake,tab,family,tableEq,supported,rowsEq⟩ :=
    annotatedRows_supportedFamily base I v parsed req source p keys ctx.issuerKey (encode n).val
      (wallet ctx.walletState n) st.1.1.2 st.1.2 st.1.1.1.2 ks H rows annotatedHit
  exact ⟨keys,keysHit,st,stHit,ctx,n,rows,H,outside,x,words,shake,tab,family,
    prep,issuerEq,evidenceEq,tableEq,supported,rowsEq⟩


/-- Erasing the retained issuer secret from a reached keyed prefix gives the
ordinary prefix support required by the frozen provision premise. -/
theorem registeredSearchSetupRawKeyed_reachedProject (keys : Fin honest → EnrollmentSecret)
    (st : KStage × Cache)
    (seen : st ∈ support (runPublic
      (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none))) :
    (forgetKeyStage base I schema st.1,st.2) ∈ support
      (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys
        (fun _ => [])) (fun _ => none)) := by
  rw [← registeredSearchSetupRawKeyed_project base I schema choose pre keys]
  simp only [runPublic,simulateQ_map,StateT.run_map,support_map]
  exact ⟨st,seen,rfl⟩

end DeviceBinding.AnonymousEnrollment.Search
