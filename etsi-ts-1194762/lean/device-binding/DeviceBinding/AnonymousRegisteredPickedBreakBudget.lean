-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedEvents
import DeviceBinding.AnonymousRegisteredEvidenceLaw
import DeviceBinding.AnonymousRegisteredSelectedHashBound

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- A certificate for the exact rows returned by the registered evidence run,
at a specified pair of public tables. The named issuer key must be the one in
the original registration. A probability estimate must establish that these
tables are the ones used by the same run. -/
def ReachedPickedBreakAt (ext table : ByteArray → BindingDigest)
    (GT HT : TomPoint) (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a : Obs)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K),
    out.1 = some e ∧ e.original.issuerKey = I.pk k ∧
    pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z ∧
    z.original.1.parsed = some a ∧
    PickedBreak base I v parsed schema p valid S T U V
      (byteOriginal (fun n => (encode n).val) e.original) accepted k z a ext table GT HT

/-- The first three break cases retain the exact registered output; the key
exists because it was sampled during the issuer setup. -/
def ReachedIssuerBreak (out : Option E × Logs honest) : Prop :=
  (∃ k, UnexplainedForge base I v schema encode p valid S T U V check k out) ∨
  (∃ k, UnexplainedKey base I v schema p valid S T U V check k out) ∨
  UnexplainedGenRel base I v schema p valid S T U V check out

/-- The commitment-opening case records the original and the selected
observations together with the external SHA evaluation used by the witness. -/
def ReachedOpeningBreakAt (ext : ByteArray → BindingDigest) (GT HT : TomPoint)
    (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs)
    ,
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
    MatchedOpeningRelation base.pedersen v
      (byteOriginal (fun n => (encode n).val) e.original) ext GT HT valid
      (pickedViews base p a b z) ((v.scalar 0).proof bbs.output)

/-- Selected hash collisions include both the selected SHA comparisons and
the BBS B0 pair, with the original's and siblings' parsed observations. -/
def ReachedSelectedHashBreakAt (table : ByteArray → BindingDigest)
    (out : Option E × Logs honest) : Prop :=
  ∃ (e : E) (z : PickedRows Row p limbs S T U V) (a b bbs : Obs)
    ,
    out.1 = some e ∧ PickedObservations base I schema p valid S T U V check e z a b bbs ∧
    (selectedCollision base.pedersen v (scheduledRound p) table parsed (pickedViews base p a b z) ∨
      collideAt table (bbsB0Address base.pedersen v bbs) (bbsB0Address base.pedersen v a))

/-- Pointwise reduction of every reached picked break to the six concrete
issuer, relation, and SHA cases. No probability premise is used. -/
theorem reachedPickedBreakAt_cases (ext table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (out : Option E × Logs honest)
    (broken : ReachedPickedBreakAt base I v parsed schema encode p valid S T U V check ext table GT HT out) :
    ReachedIssuerBreak base I v schema encode p valid S T U V check out ∨
    ReachedOpeningBreakAt base I v schema encode p valid S T U V check ext GT HT out ∨
    ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check table out := by
  obtain ⟨e,z,a,accepted,k,some_e,_,picked,ha,hit⟩ := broken
  rcases pickedBreak_events base I v parsed schema encode p valid S T U V check out e some_e
      z a k accepted ext table GT HT picked ha hit with forge | key | gen | ⟨b,bbs,obs,tail⟩
  · exact Or.inl (Or.inl ⟨k,forge⟩)
  · exact Or.inl (Or.inr (Or.inl ⟨k,key⟩))
  · exact Or.inl (Or.inr (Or.inr gen))
  · rcases tail with opening | selected | b0
    · exact Or.inr (Or.inl ⟨e,z,a,b,bbs,some_e,obs,opening⟩)
    · exact Or.inr (Or.inr ⟨e,z,a,b,bbs,some_e,obs,Or.inl selected⟩)
    · exact Or.inr (Or.inr ⟨e,z,a,b,bbs,some_e,obs,Or.inr b0⟩)

/-- At the actual base-address restriction of one fixed public SHA, either
selected-hash break is detected by the registered comparison audit of those
same returned rows. This discharges the pointwise part of the hash reduction;
its lazy-table probability transport is a separate obligation. -/
theorem reachedSelectedHashBreakAt_fixed_detects (H : ByteArray → BindingDigest)
    (out : Option E × Logs honest)
    (hit : ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check
      (H ∘ replayAddress 0) out) :
    simulateQ (Signing.Table.fixed H) (checkSelectedComparisons
      (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
        p valid S T U V (fun _ _ => check) out.1)) = pure true := by
  obtain ⟨e,z,a,b,bbs,some_e,⟨picked,ha,hb,hbb⟩,collision⟩ := hit
  rw [some_e]
  exact registeredComparison_detects base I v parsed schema (fun n => (encode n).val)
    p valid S T U V (fun _ _ => check) e z a b bbs picked ha hb hbb H collision

variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable [SampleableType Nonce]

/-- Conditional fixed-table union bookkeeping on the actual evidence law.
This is not yet a same-run cryptographic budget: the evidence output erases
the SHA table, so its provenance and the three named advantages remain open. -/
theorem reachedPickedBreakAt_le (ext table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (issuerAdv openingAdv selectedHashAdv : ENNReal)
    (hIssuer : Pr{let out ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      ReachedIssuerBreak base I v schema encode p valid S T U V check out] ≤ issuerAdv)
    (hOpening : Pr{let out ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      ReachedOpeningBreakAt base I v schema encode p valid S T U V check ext GT HT out] ≤ openingAdv)
    (hSelectedHash : Pr{let out ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check table out] ≤ selectedHashAdv) :
    Pr{let out ← registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V}[
      ReachedPickedBreakAt base I v parsed schema encode p valid S T U V check ext table GT HT out] ≤
      issuerAdv + openingAdv + selectedHashAdv := by
  let run := registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V
  let issuerCase : Option E × Logs honest → Prop := ReachedIssuerBreak base I v schema encode p valid S T U V check
  let openingCase : Option E × Logs honest → Prop := ReachedOpeningBreakAt base I v schema encode p valid S T U V check ext GT HT
  let hashCase : Option E × Logs honest → Prop := ReachedSelectedHashBreakAt base I v parsed schema p valid S T U V check table
  have cover := prEvent_mono run _ _ (fun out h =>
    reachedPickedBreakAt_cases base I v parsed schema encode p valid S T U V check ext table GT HT out h)
  have remaining : Pr{let out ← run}[openingCase out ∨ hashCase out] ≤ openingAdv + selectedHashAdv :=
    (prEvent_or_le run openingCase hashCase).trans (add_le_add hOpening hSelectedHash)
  have all : Pr{let out ← run}[issuerCase out ∨ openingCase out ∨ hashCase out] ≤
      issuerAdv + (openingAdv + selectedHashAdv) :=
    (prEvent_or_le run issuerCase (fun out => openingCase out ∨ hashCase out)).trans
      (add_le_add hIssuer remaining)
  simpa only [add_assoc] using cover.trans all

end DeviceBinding.AnonymousEnrollment.Search
