-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredKeyedSelectedProjection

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

/-- Erasing the key from the measured selected-report run gives the exact
unkeyed raw setup with all three probes on one lazy SHA table. -/
theorem registeredEvidenceKeyedSelectedReportRun_unkeyed_raw
    (p : Profile) (valid : base.transfer.Valid)
    (check : I.PK → ByteArray → Obs → Bool) (S T U V : Nat) :
    (fun z => ((Option.map Prod.snd z.1,z.2.1,z.2.2.1),z.2.2.2)) <$>
      registeredEvidenceKeyedSelectedReportRun base I v parsed req source schema choose pre
        wallet encode p valid check S T U V =
    (do let keys ← sampleHonestKeys honest
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>= fun st =>
            registeredSearchReport base
              (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
              p S T U V st.1.1.2 >>= fun z =>
            let e := evidenceOfStageRows base I schema p st z.1
            (fun hit => ((e,z.2.1,z.2.2),hit)) <$>
              checkSelectedComparisons
                (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
                  p valid S T U V check e)) (fun _ => none)) := by
  unfold registeredEvidenceKeyedSelectedReportRun
  simp only [map_bind]
  apply bind_congr
  intro keys
  have raw :
      (fun z => ((Option.map Prod.snd z.1,z.2.1,z.2.2.1),z.2.2.2)) <$>
        (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
          registeredEvidenceKeyedSelectedReportAfter base I v parsed req source schema wallet encode
            keys p valid check S T U V) =
      (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>= fun st =>
        registeredSearchReport base
          (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
          p S T U V st.1.1.2 >>= fun z =>
        let e := evidenceOfStageRows base I schema p st z.1
        (fun hit => ((e,z.2.1,z.2.2),hit)) <$>
          checkSelectedComparisons
            (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
              p valid S T U V check e)) := by
    rw [map_bind,← registeredSearchSetupRawKeyed_project base I schema choose pre keys,
      bind_map_left]
    apply bind_congr
    intro st
    have after := registeredEvidenceKeyedSelectedReportAfter_project base I v parsed req source
      schema wallet encode keys p valid check S T U V st
    have mapped := congrArg
      (fun P : OracleComp Raw (Option E × Bool × Bool × Bool) =>
        (fun z => ((z.1,z.2.1,z.2.2.1),z.2.2.2)) <$> P) after
    simpa [map_bind,forgetKeyStage,forgetKeyCaptured,Functor.map_map,Function.comp_def] using mapped
  have law := congrArg
    (fun P : OracleComp Raw ((Option E × Bool × Bool) × Bool) =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none)) raw
  simpa only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map,
    Function.comp_def] using law

end DeviceBinding.AnonymousEnrollment.Search
