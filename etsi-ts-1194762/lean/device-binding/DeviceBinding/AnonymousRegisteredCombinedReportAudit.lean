-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedAuditEncoded
import DeviceBinding.AnonymousRegisteredUnexplainedReportLaw
import DeviceBinding.AnonymousRegisteredSelectedReportMixture

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryTrials Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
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
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

private theorem combined_table_run_map {A B : Type} (P : OracleComp Raw A)
    (f : A → B) (initial : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (f <$> P) initial =
      f <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial := by
  simp only [Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]

/-- Execute both the prior/field probes and the selected comparisons on one
lazy public SHA table after constructing the same registered evidence. -/
noncomputable def registeredEvidenceCombinedReportAuditRun (p : Profile)
    (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    ProbComp ((Option E × Bool × Bool) × Bool) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []) >>= fun st =>
      registeredSearchReport base
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
        p S T U V st.1.1.2 >>= fun z =>
      let e := evidenceOfStageRows base I schema p st z.1
      (fun hit => ((e,z.2.1,z.2.2),hit)) <$>
        checkSelectedComparisons
          (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
            p valid S T U V check e)) (fun _ => none)

/-- Erasing the selected flag leaves the exact joint evidence and T1/T2
report, including every abort and the two flags. -/
theorem registeredEvidenceCombinedReportAuditRun_report (p : Profile)
    (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    (fun z => z.1) <$>
      registeredEvidenceCombinedReportAuditRun base I v parsed req source schema choose pre wallet encode
        p valid S T U V check =ᵈ
      registeredEvidenceReportRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  simp only [registeredEvidenceCombinedReportAuditRun,registeredEvidenceReportRun,map_bind]
  apply EvalDistEq.bind_right
  intro keys
  rw [← combined_table_run_map]
  apply rawRun_law
  intro H
  simp only [registeredEvidenceReportExperiment,simulateQ_map,simulateQ_bind,
    checkSelectedComparisons_fixed, map_pure, bind_pure_comp, map_bind]
  apply EvalDistEq.bind_right
  intro st
  exact EvalDistEq.rfl

/-- The selected flag has the law of the ordinary selected-audit run, with
all prior and field report reads on the same public table. -/
theorem registeredEvidenceCombinedReportAuditRun_selected (p : Profile)
    (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    (fun z => z.2) <$>
      registeredEvidenceCombinedReportAuditRun base I v parsed req source schema choose pre wallet encode
        p valid S T U V check =ᵈ
    (fun z => z.2) <$>
      registeredEvidenceSelectedAuditRun base I v parsed req source schema choose pre wallet encode
        p valid S T U V check := by
  simp only [registeredEvidenceCombinedReportAuditRun,registeredEvidenceSelectedAuditRun,map_bind]
  apply EvalDistEq.bind_right
  intro keys
  rw [← combined_table_run_map,← combined_table_run_map]
  apply rawRun_law
  intro H
  simp only [simulateQ_map,simulateQ_bind,checkSelectedComparisons_fixed,
    map_pure,bind_pure_comp,Functor.map_map]
  let F : Option E → Bool := selectedAuditAt base I v parsed schema encode p valid S T U V check
    (H ∘ replayAddress 0)
  have raw := registeredReplay_evidence_raw base I v parsed req source schema choose pre
    wallet encode keys (fun _ => []) p S T U V
  have actualEq :
      (fun a => F a.1) <$>
        simulateQ (Signing.Table.fixed H)
          (MultiUser.run keys
            (registeredReplayClient base I v parsed req source schema choose pre
              (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys))
            (fun _ => [])) =
      F <$> simulateQ (Signing.Table.fixed H)
        (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []) >>=
          registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V) := by
    calc
      _ = simulateQ (Signing.Table.fixed H)
            (F <$> ((fun a => a.1) <$>
              MultiUser.run keys
                (registeredReplayClient base I v parsed req source schema choose pre
                  (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys))
                (fun _ => []))) := by
          simp only [simulateQ_map,Functor.map_map,Function.comp_def]
      _ = simulateQ (Signing.Table.fixed H)
            (F <$> (registeredSearchSetupRaw base I schema choose pre keys (fun _ => []) >>=
              registeredEvidenceAfter base I v parsed req source schema wallet encode keys p S T U V)) := by
          rw [raw]
      _ = _ := by simp only [simulateQ_map]
  change _ =ᵈ (fun a => F a.1) <$>
    simulateQ (Signing.Table.fixed H)
      (MultiUser.run keys
        (registeredReplayClient base I v parsed req source schema choose pre
          (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys))
        (fun _ => []))
  rw [actualEq]
  simp only [map_bind,simulateQ_bind,registeredEvidenceAfter_rows,simulateQ_map]
  apply EvalDistEq.bind_right
  intro st
  simp only [registeredSearchReport,registeredFieldB0Report,simulateQ_bind,
    readFieldB0Pairs_fixed,registeredPriorPinProbe_fixed,simulateQ_map,
    map_pure,bind_pure_comp,Functor.map_map]
  exact EvalDistEq.rfl

/-- The selected flag in the same combined run inherits the encoded-nonce
birthday bound. -/
theorem registeredEvidenceCombinedReportAuditRun_selected_le_encoded (p : Profile)
    (valid : base.transfer.Valid) (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (qKeys qIssue h s r : Nat)
    (keysBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3+2*limbs+3*Fintype.card (Option (PARoles p))
    let Q := ((qKeys+qIssue)+(passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U))+passes*s+4*m
    Pr{let z ← (registeredEvidenceCombinedReportAuditRun base I v parsed req source schema
      choose pre wallet encode p valid S T U V check)}[z.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro reads passes m Q
  have flag := registeredEvidenceCombinedReportAuditRun_selected base I v parsed req source
    schema choose pre wallet encode p valid S T U V check
  have rate := flag.prEvent_eq (fun b => b = true)
  rw [prEvent_map] at rate
  rw [rate]
  simpa only [prEvent_map] using
    (registeredEvidenceSelectedAuditRun_le_encoded base I v parsed req source schema
      choose pre wallet encode p valid S T U V check qKeys qIssue h s r
      keysBound issueBound walletBound signBound sourceBound)

end DeviceBinding.AnonymousEnrollment.Search
