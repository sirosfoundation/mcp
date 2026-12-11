-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedCoupling
import DeviceBinding.AnonymousRegisteredExceptionEvents
import DeviceBinding.AnonymousRegisteredSearchFinalCoupling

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
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Report" => List Row × Bool × Bool

/-- The evidence constructor on the exact stage and returned physical rows. -/
noncomputable def evidenceOfStageRows (p : Profile) (st : Stage) (rows : List Row) : Option E :=
  match st.1.1.1 with
  | none => none
  | some (ctx,n) => registeredEvidence base I schema p ctx n st.1.1.2 rows

/-- The raw evidence suffix is the raw row suffix followed by this projection.
It makes the prefix read log available to the report without rerunning setup. -/
theorem registeredEvidenceAfter_rows (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) (st : Stage) :
    registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V st =
      evidenceOfStageRows base I schema p st <$>
        registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st := by
  rcases st with ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none => simp [registeredEvidenceAfter, evidenceOfStageRows, registeredSearchAfter]
  | some item =>
    rcases item with ⟨ctx,n⟩
    rfl

/-- The original evidence component of the actual registered run is the
recorded raw setup and suffix, interpreted by one lazy public SHA table. -/
theorem registeredEvidenceRun_raw (p : Profile) (S T U V : Nat) :
    (fun z => z.1) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V =
      (do let keys ← sampleHonestKeys honest
          Signing.Table.run (fun _ => $ᵗ BindingDigest)
            (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>=
              registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V)
            (fun _ => none)) := by
  simp only [registeredEvidenceRun,map_bind,Signing.Table.run,Functor.map_map]
  apply bind_congr
  intro keys
  rw [← registeredReplay_evidence_raw base I v parsed req source schema choose pre wallet encode keys
    (fun _ => []) p S T U V]
  simp only [simulateQ_map, StateT.run_map, Functor.map_map, Function.comp_def]

/-- The measured run retains the registered evidence and the T1/T2 flags
from the same reached setup, rows and public table. -/
noncomputable def registeredEvidenceReportExperiment
    (keys : Fin honest → EnrollmentSecret) (p : Profile) (S T U V : Nat) :
    OracleComp Raw (Option E × Bool × Bool) :=
  registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>= fun st =>
    (fun z => (evidenceOfStageRows base I schema p st z.1,z.2.1,z.2.2)) <$>
      registeredSearchReport base
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
        p S T U V st.1.1.2

noncomputable def registeredEvidenceReportRun (p : Profile) (S T U V : Nat) :
    ProbComp (Option E × Bool × Bool) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredEvidenceReportExperiment base I v parsed req source schema choose pre wallet encode
      keys p S T U V) (fun _ => none)

/-- Erasing the probes on the measured run recovers the evidence marginal of
the actual registered client. -/
theorem registeredEvidenceReportRun_evidence (p : Profile) (S T U V : Nat) :
    (fun z => z.1) <$>
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V =ᵈ
    (fun z => z.1) <$>
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  rw [registeredEvidenceRun_raw]
  simp only [registeredEvidenceReportRun, map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  change Prod.fst <$> (Prod.fst <$> runPublic _ (fun _ => none)) =ᵈ
    Prod.fst <$> runPublic _ (fun _ => none)
  simp only [registeredEvidenceReportExperiment, rawRun_bind, map_bind, Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro st
  have erase := (registeredSearchReport_rows base
    (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
    p S T U V st.1.1.1.2 st.2).map (evidenceOfStageRows base I schema p st.1)
  simpa only [Signing.Table.run, runPublic, simulateQ_map, StateT.run_map, Functor.map_map,
    Function.comp_def, registeredEvidenceAfter_rows] using erase

private theorem evidenceReport_flags_raw (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    (fun z => (z.2.1,z.2.2)) <$>
      registeredEvidenceReportExperiment base I v parsed req source schema choose pre wallet encode
        keys p S T U V =
    (fun z => (z.2.1,z.2.2)) <$>
      registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
        keys (fun _ => []) p S T U V := by
  simp only [registeredEvidenceReportExperiment, registeredSearchExperiment,
    map_bind, Functor.map_map]

/-- Both flags on the evidence-augmented experiment have the exact law of
the physical search reports. -/
theorem registeredEvidenceReportRun_flags (p : Profile) (S T U V : Nat) :
    (fun z => (z.2.1,z.2.2)) <$>
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V =ᵈ
    (fun z => (z.2.1,z.2.2)) <$>
      registeredSearchRun base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V := by
  simp only [registeredEvidenceReportRun, registeredSearchRun, map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  have law := congrArg
    (fun P : OracleComp Raw (Bool × Bool) =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest) P (fun _ => none))
    (evidenceReport_flags_raw base I v parsed req source schema choose pre wallet encode keys p S T U V)
  have same :
      (fun z => (z.2.1,z.2.2)) <$>
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredEvidenceReportExperiment base I v parsed req source schema choose pre wallet encode
            keys p S T U V) (fun _ => none) =
      (fun z => (z.2.1,z.2.2)) <$>
        Signing.Table.run (fun _ => $ᵗ BindingDigest)
          (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
            keys (fun _ => []) p S T U V) (fun _ => none) := by
    simpa only [Signing.Table.run, simulateQ_map, StateT.run_map,
      Functor.map_map, Function.comp_def] using law
  rw [same]

private theorem evidenceReport_pinProjection (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []))
        (fun _ => none) >>= fun st =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 >>=
          registeredPriorPinProbe base p st.1.1.1.2) st.2) =
      registeredNativePriorPinGame base I req source v parsed schema choose pre wallet encode
        keys (fun _ => []) p S T U V := by
  unfold registeredNativePriorPinGame registeredSearchSetupRaw
  apply bind_congr
  intro st
  unfold registeredSearchAfter
  rcases st.1.1.1.1 with _ | ⟨ctx,n⟩
  · rfl
  · rfl

private theorem evidenceReport_prior_law (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    (fun z => z.2.1) <$>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
          keys (fun _ => []) p S T U V) (fun _ => none) =ᵈ
      registeredNativePriorPinGame base I req source v parsed schema choose pre wallet encode
        keys (fun _ => []) p S T U V := by
  rw [← evidenceReport_pinProjection base I v parsed req source schema choose pre wallet encode keys p S T U V]
  change (fun z : Report => z.2.1) <$> (Prod.fst <$>
    runPublic (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
      keys (fun _ => []) p S T U V) (fun _ => none)) =ᵈ
    (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []))
      (fun _ => none) >>= fun st =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 >>=
          registeredPriorPinProbe base p st.1.1.1.2) st.2)
  simp only [registeredSearchExperiment, rawRun_bind, map_bind, Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro st
  simpa only [Signing.Table.run, runPublic, Functor.map_map] using
    registeredSearchReport_prior base
      (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
      p S T U V st.1.1.1.2 st.2

/-- The T1 report is measured on the very registered evidence experiment.
Its budget is the existing native prior-pin bound, including both nonce hits
and the original-read cross term. -/
theorem registeredEvidenceReportRun_prior_le (p : Profile) (S T U V : Nat)
    (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail)
    (encodeInj : Function.Injective encode)
    (sameNonce : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (fits : limbs*base.transfer.reps ≤ 65536) (qKeys qIssue h s r : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      z.2.1 = true] ≤
      (qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9*qPre : Nat) : ENNReal) / (2^256 : ENNReal))) := by
  intro qPre qOriginal
  have flags := (registeredEvidenceReportRun_flags base I v parsed req source schema choose pre wallet encode p S T U V).map Prod.fst
  have same :
      Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[
        z.2.1 = true] =
      Pr{let z ← registeredSearchRun base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V}[
        z.2.1 = true] := by
    simpa only [prEvent_map, Functor.map_map, Function.comp_def] using
      flags.prEvent_eq (fun b => b = true)
  rw [same]
  unfold registeredSearchRun
  apply prEvent_bind_le_of_forall_le
  intro keys
  have law := evidenceReport_prior_law base I v parsed req source schema choose pre wallet encode keys p S T U V
  have rate := law.prEvent_eq (fun b => b = true)
  rw [prEvent_map] at rate
  rw [rate]
  exact registeredNativePriorPinGame_le base I req source v parsed schema choose pre wallet encode
    keys (fun _ => []) p S T U V tail addresses encodeInj sameNonce pairing bp2 fits
    qKeys qIssue h s r (keyBound _) issueBound walletBound signBound sourceBound ν point

private theorem evidenceReport_setupBudget (keys : Fin honest → EnrollmentSecret)
    (qKeys qIssue : Nat)
    (keyBound : IsQueryBoundP (choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []))
      rawShaQuery (qKeys+qIssue) := by
  let pub := honestPublicKey ∘ keys
  let P := registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub
  have law := registeredPrefixPorts_recorded_eq I schema choose pre (Nonce := Nonce) pub
  have sha : IsQueryBoundP P (fun t => t.isRight = true) (qKeys+qIssue) := by
    rw [← isQueryBoundP_map_iff (f := fun z => (recordedSetupContext I schema z.1,z.2)), ← law]
    exact registeredPrefixPorts_shaBudget I schema choose pre (Nonce := Nonce) pub qKeys qIssue keyBound issueBound
  have sign : IsQueryBoundP P (fun t => nativeSignCost t = true) 0 := by
    rw [← isQueryBoundP_map_iff (f := fun z => (recordedSetupContext I schema z.1,z.2)), ← law]
    exact registeredPrefixPorts_noSigning I schema choose pre (Nonce := Nonce) pub
  refine IsQueryBoundP.of_imp (fun q hq => ?_)
    (run_challengerShaBudget keys P (fun _ => []) (qKeys+qIssue) 0 sha sign)
  cases q <;> simp_all [rawShaQuery]

private theorem evidenceReport_rowsBudget (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V h s r : Nat) (st : Stage)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    IsQueryBoundP (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
      rawShaQuery (registeredSearchRowsSHA base p S T U V h s r) := by
  unfold registeredSearchAfter
  rcases st.1.1.1 with _ | ⟨ctx,n⟩
  · exact isQueryBoundP_pure _ _ _
  · exact registeredRawRows_shaBudget base I v parsed req source keys p ctx.issuerKey (encode n).val
      (wallet ctx.walletState n) S T U V st.1.2 st.2 h s r (registeredSearchNativeReadCap base p)
      (walletBound _ _) (signBound _ _) (sourceBound _ _)
      (registeredVerifierReads_publicBudget base.pedersen v parsed)

private theorem evidenceReport_field_law (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V : Nat) :
    (fun z => z.2.2) <$>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
          keys (fun _ => []) p S T U V) (fun _ => none) =ᵈ
      (fun z => z.2) <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base
          (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>=
            registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V)
          id p S T U V) (fun _ => none) := by
  rw [registeredFieldB0Report_afterPrefix]
  change (fun z : Report => z.2.2) <$> (Prod.fst <$>
    runPublic (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode
      keys (fun _ => []) p S T U V) (fun _ => none)) =ᵈ
    ((fun z => z.2) <$> (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []))
      (fun _ => none) >>= fun st =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base
          (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
          id p S T U V) st.2))
  simp only [registeredSearchExperiment, rawRun_bind, map_bind, Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro st
  simpa only [Signing.Table.run, runPublic, Functor.map_map] using
    (registeredSearchReport_field base
      (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
      p S T U V st.1.1.1.2 st.2).map Prod.snd

/-- The T2 report on the registered evidence experiment obeys the public-SHA
birthday charge, with the exact prefix, selected-row and probe budgets. -/
theorem registeredEvidenceReportRun_field_le (p : Profile) (S T U V : Nat)
    (qKeys qIssue h s r : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let Q := qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r+registeredFieldB0Extra p U
    Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      z.2.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro Q
  have flags := (registeredEvidenceReportRun_flags base I v parsed req source schema choose pre wallet encode p S T U V).map Prod.snd
  have same :
      Pr{let z ← registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V}[
        z.2.2 = true] =
      Pr{let z ← registeredSearchRun base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V}[
        z.2.2 = true] := by
    simpa only [prEvent_map, Functor.map_map, Function.comp_def] using
      flags.prEvent_eq (fun b => b = true)
  rw [same]
  unfold registeredSearchRun
  apply prEvent_bind_le_of_forall_le
  intro keys
  have law := evidenceReport_field_law base I v parsed req source schema choose pre wallet encode keys p S T U V
  have rate := law.prEvent_eq (fun b => b = true)
  rw [prEvent_map] at rate
  rw [rate]
  rw [prEvent_map]
  exact registeredFieldB0Report_birthday base
    (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys (fun _ => []) >>=
      registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V)
    id p S T U V (qKeys+qIssue+registeredSearchRowsSHA base p S T U V h s r)
    (isQueryBoundP_bind
      (evidenceReport_setupBudget base I schema choose pre keys qKeys qIssue (keyBound _) issueBound)
      (fun st _ => evidenceReport_rowsBudget base I v parsed req source schema wallet encode keys
        p S T U V h s r st walletBound signBound sourceBound))

end DeviceBinding.AnonymousEnrollment.Search
