-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedTraceDetector
import DeviceBinding.AnonymousRegisteredUnexplainedReportLaw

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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps

omit [SampleableType Nonce] in
/-- The selected-report keyed suffix erases to the ordinary registered
report and selected comparison on the same recorded stage. -/
theorem registeredEvidenceKeyedSelectedReportAfter_project
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) (st : KStage) :
    (fun z => (Option.map Prod.snd z.1,z.2.1,z.2.2.1,z.2.2.2)) <$>
      registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
        keys p valid check S T U V st =
    (fun z => (evidenceOfStageRows base I schema p (forgetKeyStage base I schema st) z.1.1,
      z.1.2.1,z.1.2.2,z.2)) <$>
      (registeredSearchReport base
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V
          (forgetKeyStage base I schema st)) p S T U V st.1.1.2 >>= fun z =>
        (fun hit => (z,hit)) <$> checkSelectedComparisons
          (registeredComparisonList base I v parsed schema (fun m => (encode m).val)
            p valid S T U V check
            (evidenceOfStageRows base I schema p (forgetKeyStage base I schema st) z.1))) := by
  rcases st with ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none =>
    simp [registeredEvidenceKeyedSelectedReportAfter,registeredSearchAfter,evidenceOfStageRows,
      forgetKeyStage,forgetKeyCaptured,registeredSearchReport,registeredFieldB0Report,
      registeredPriorPinProbe,registeredFieldB0Pairs,readFieldB0Pairs,
      checkSelectedComparisons,registeredComparisonList,comparisonPairs]
  | some item =>
    rcases item with ⟨⟨k,ctx⟩,n⟩
    simp [registeredEvidenceKeyedSelectedReportAfter,registeredSearchAfter,evidenceOfStageRows,
      forgetKeyStage,forgetKeyCaptured,Functor.map_map,Option.map_map,Function.comp_def]

end DeviceBinding.AnonymousEnrollment.Search
