-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedEvents

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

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
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- After the recorded setup, the registered rows and the evidence they form. -/
noncomputable def registeredEvidenceAfter (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (S T U V : Nat) (st : Stage) : OracleComp Raw (Option E) :=
  match st.1.1.1 with
  | none => pure none
  | some (ctx,n) =>
    registeredEvidence base I schema p ctx n st.1.1.2 <$>
      registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V st.1.2 st.2

/-- At each key vector and initial history, the evidence returned by the
actual registered client is the recorded setup followed by the evidence of
its registered rows. -/
theorem registeredReplay_evidence_raw (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    (fun z => z.1) <$>
      MultiUser.run keys (registeredReplayClient base I v parsed req source schema choose pre
        (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) logs =
    registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs >>=
      registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V := by
  unfold registeredReplayClient
  rw [← registeredPrefixPorts,registeredPrefixPorts_recorded_eq]
  simp only [bind_map_left,MultiUser.run_bind,map_bind,registeredSearchSetupRaw]
  apply bind_congr
  rintro ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none => rfl
  | some item =>
    rcases item with ⟨ctx,n⟩
    simp only [recordedSetupContext,Option.map_some,registeredEvidenceAfter,registeredRawRows]
    rw [MultiUser.run_bind, MultiUser.nativeCoins]
    simp only [bind_map_left,map_bind]
    apply bind_congr
    intro words
    simp only [bind_pure_comp,MultiUser.run,simulateQ_map,StateT.run_map,Functor.map_map]

end DeviceBinding.AnonymousEnrollment.Search
