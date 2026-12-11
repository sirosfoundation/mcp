-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedTableTrace
import DeviceBinding.AnonymousRegisteredSearchFinalCoupling

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryTrials Rewinding
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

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
local notation "KStage" => ((Option ((I.K × Ctx) × Nonce) × List PrefixHashRead) × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest

/-- The finite exterior for a reached keyed prefix covers both the prior
probe and scheduled-field B0 probe on the same returned rows and SHA table. -/
theorem registeredKeyedStage_withBothReports (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (_prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ∃ ks : Finset ByteArray,
      ((fun z => (z.2,
        fixedPriorScore p limbs base.transfer.reps st.1.1.1.2 z.1
          (z.2.getLast?.bind (fun row => row.1.forkCenter)),
        fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2))) <$>
        annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val st.1.1.1.2 ks
          keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (registeredSearchReport base
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) p S T U V st.1.1.1.2) st.2 := by
  have live := registeredSearchSetupRawKeyed_live base I schema choose pre keys st seen
  exact annotatedRows_withBothReports base I v parsed req source keys p ctx.issuerKey (encode n).val
    (wallet ctx.walletState n) S T U V st.1.1.1.2 st.1.1.2 st.1.2 st.2 fitI
    (fun q => live.base q) (fun i => live.pool i)


local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The report-aware suffix retains H, keyed evidence, and both flags from
one annotated row draw. -/
noncomputable def registeredKeyedReportAnnotatedSuccess (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    ProbComp (Option ((ByteArray → BindingDigest) × (I.K × E)) × Bool × Bool) :=
  let ks : Finset ByteArray := Classical.choose (registeredKeyedStage_withBothReports base I v parsed
    req source schema choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
  (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.2).map
      (fun e => (z.1,(k,e))),
    fixedPriorScore p limbs base.transfer.reps st.1.1.1.2 z.1
      (z.2.getLast?.bind (fun row => row.1.forkCenter)),
    fieldB0Hit z.1 (registeredFieldB0Pairs base p S T U V z.2))) <$>
    annotatedRows base I v parsed req source p ctx.issuerKey (encode n).val st.1.1.1.2 ks
      keys (wallet ctx.walletState n) st.1.1.2 st.1.2 S T U V

/-- Erasing H from the successful report trace gives the actual keyed
registered-search report, with both flags and evidence jointly retained. -/
theorem registeredKeyedReportAnnotatedSuccess_project (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (fitI : limbs*base.transfer.reps ≤ 65536)
    (st : KStage × Cache) (seen : st ∈ support
      (runPublic (registeredSearchSetupRawKeyed base I schema choose pre keys) (fun _ => none)))
    (k : I.K) (ctx : Ctx) (n : Nonce)
    (prepared : st.1.1.1.1 = some ((k,ctx),n)) :
    (fun z => ((Option.map Prod.snd z.1),z.2.1,z.2.2)) <$>
      registeredKeyedReportAnnotatedSuccess base I v parsed req source schema choose pre wallet encode
        keys p S T U V fitI st seen k ctx n prepared =ᵈ
    (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.1).map (Prod.mk k),
      z.2.1,z.2.2)) <$>
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (registeredSearchReport base
        (registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2) p S T U V st.1.1.1.2) st.2 := by
  have law := Classical.choose_spec (registeredKeyedStage_withBothReports base I v parsed
    req source schema choose pre wallet encode keys p S T U V fitI st seen k ctx n prepared)
  have mapped := law.map (fun z => ((registeredEvidence base I schema p ctx n st.1.1.1.2 z.1).map
    (Prod.mk k),z.2.1,z.2.2))
  simpa only [registeredKeyedReportAnnotatedSuccess,Functor.map_map,Option.map_map,
    Function.comp_def] using mapped

end DeviceBinding.AnonymousEnrollment.Search
