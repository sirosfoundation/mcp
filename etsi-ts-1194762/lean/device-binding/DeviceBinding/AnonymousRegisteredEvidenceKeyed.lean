-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedReportLaw

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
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
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "KCaptured" => Option ((I.K × Ctx) × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "KStage" => (KCaptured × LocalShakeCache) × Logs honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- The recorded prefix retains exactly the sampled issuer secret key. -/
noncomputable def registeredSetupKeyedRecorded (pub : Fin honest → PublicKey) :
    OracleComp MixedPublicReads KCaptured := do
  let (prepared,reads) ← recordPrefix (publicPrefixKeyed I schema choose pre pub)
  match prepared with
  | none => pure (none,reads)
  | some p =>
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    pure (some (p,nonce),reads)

def forgetKeyCaptured (st : KCaptured) : Captured :=
  (st.1.map (fun x => (x.1.2,x.2)),st.2)

theorem registeredSetupKeyedRecorded_project (pub : Fin honest → PublicKey) :
    forgetKeyCaptured base I schema <$> registeredSetupKeyedRecorded base I schema choose pre pub =
      registeredSetupRecorded I schema choose pre (Nonce := Nonce) pub := by
  unfold registeredSetupKeyedRecorded registeredSetupRecorded
  rw [← publicPrefixKeyed_project I schema choose pre pub]
  simp only [recordPrefix, recordPrefixFrom_map, map_bind, bind_map_left]
  apply bind_congr
  rintro ⟨prepared,reads⟩
  cases prepared with
  | none => rfl
  | some item =>
    rcases item with ⟨k,ctx⟩
    simp only [map_bind]
    apply bind_congr
    intro n
    rfl

noncomputable def registeredPrefixPortsKeyedRecorded (pub : Fin honest → PublicKey) :
    OracleComp (Ports honest) (KCaptured × LocalShakeCache) :=
  simulateQ (translatePort (replayAddress 0))
    (localRun (simulateQ mixedWalletPort (registeredSetupKeyedRecorded base I schema choose pre pub))
      (fun _ => none))

theorem registeredPrefixPortsKeyedRecorded_project (pub : Fin honest → PublicKey) :
    (fun z => (forgetKeyCaptured base I schema z.1,z.2)) <$>
      registeredPrefixPortsKeyedRecorded base I schema choose pre pub =
      registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub := by
  have law := congrArg
    (fun P : OracleComp MixedPublicReads Captured =>
      simulateQ (translatePort (honest := honest) (replayAddress 0))
        (localRun (simulateQ (mixedWalletPort (honest := honest)) P) (fun _ => none)))
    (registeredSetupKeyedRecorded_project base I schema choose pre pub)
  simpa only [registeredPrefixPortsKeyedRecorded, registeredPrefixPortsRecorded,
    localRun, simulateQ_map, StateT.run_map, Functor.map_map, Function.comp_def,
    forgetKeyCaptured] using law

def forgetKeyStage (st : KStage) : Stage :=
  ((forgetKeyCaptured base I schema st.1.1,st.1.2),st.2)

noncomputable def registeredSearchSetupRawKeyed (keys : Fin honest → EnrollmentSecret) :
    OracleComp Raw KStage :=
  MultiUser.run keys (registeredPrefixPortsKeyedRecorded base I schema choose pre
    (Nonce := Nonce) (honestPublicKey ∘ keys)) (fun _ => [])

theorem registeredSearchSetupRawKeyed_project (keys : Fin honest → EnrollmentSecret) :
    forgetKeyStage base I schema <$> registeredSearchSetupRawKeyed base I schema choose pre keys =
      registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) := by
  have law := congrArg
    (fun P : OracleComp (Ports honest) (Captured × LocalShakeCache) =>
      MultiUser.run keys P (fun _ => []))
    (registeredPrefixPortsKeyedRecorded_project base I schema choose pre
      (Nonce := Nonce) (honestPublicKey ∘ keys))
  change (fun z : KStage => ((forgetKeyCaptured base I schema z.1.1,z.1.2),z.2)) <$>
    MultiUser.run keys (registeredPrefixPortsKeyedRecorded base I schema choose pre
      (Nonce := Nonce) (honestPublicKey ∘ keys)) (fun _ => []) =
    MultiUser.run keys (registeredPrefixPortsRecorded I schema choose pre
      (Nonce := Nonce) (honestPublicKey ∘ keys)) (fun _ => [])
  simpa only [MultiUser.run, simulateQ_map, StateT.run_map,
    Functor.map_map, Function.comp_def] using law

/-- Continue the recorded registered run while retaining the issuer key in
the evidence returned by a successful setup and selected replay. -/
noncomputable def registeredEvidenceAfterKeyed (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : KStage) :
    OracleComp Raw (Option (I.K × E)) :=
  match st.1.1.1 with
  | none => pure none
  | some ((k,ctx),n) =>
    (fun rows => (registeredEvidence base I schema p ctx n st.1.1.2 rows).map (Prod.mk k)) <$>
      registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V st.1.2 st.2

theorem registeredEvidenceAfterKeyed_project (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : KStage) :
    (Option.map Prod.snd) <$>
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V st =
      registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V
        (forgetKeyStage base I schema st) := by
  rcases st with ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none => rfl
  | some item =>
    rcases item with ⟨⟨k,ctx⟩,n⟩
    simp only [registeredEvidenceAfterKeyed, registeredEvidenceAfter, forgetKeyStage,
      forgetKeyCaptured, Option.map_some, Functor.map_map, Function.comp_def,
      Option.map_map]
    simp

/-- A keyed extension of the actual registered evidence marginal. The
registration-abort branch remains `none`; no issuer key is fabricated there. -/
noncomputable def registeredEvidenceKeyedRun (p : Profile) (S T U V : Nat) :
    ProbComp (Option (I.K × E)) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
      registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V)
    (fun _ => none)

/-- Erasing the retained issuer key recovers the evidence component of the
exact registered run, including registration aborts, original issuance,
pre-nonce reads, and the selected replay rows. -/
theorem registeredEvidenceKeyedRun_project (p : Profile) (S T U V : Nat) :
    (Option.map Prod.snd) <$>
      registeredEvidenceKeyedRun base I v parsed req source schema choose pre wallet encode p S T U V =
      (fun z => z.1) <$>
        registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  rw [registeredEvidenceRun_raw]
  simp only [registeredEvidenceKeyedRun, map_bind]
  apply bind_congr
  intro keys
  have raw :
      (Option.map Prod.snd) <$>
        (registeredSearchSetupRawKeyed base I schema choose pre keys >>=
          registeredEvidenceAfterKeyed base I v parsed req source schema wallet encode keys p S T U V) =
      (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>=
        registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V) := by
    rw [map_bind, ← registeredSearchSetupRawKeyed_project base I schema choose pre keys,
      bind_map_left]
    apply bind_congr
    intro st
    exact registeredEvidenceAfterKeyed_project base I v parsed req source schema wallet encode keys p S T U V st
  have law := congrArg
    (fun P : OracleComp Raw (Option E) =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none)) raw
  simpa only [Signing.Table.run, simulateQ_map, StateT.run_map,
    Functor.map_map, Function.comp_def] using law

end DeviceBinding.AnonymousEnrollment.Search
