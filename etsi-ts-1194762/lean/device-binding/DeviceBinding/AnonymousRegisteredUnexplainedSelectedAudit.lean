-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedReportLaw
import DeviceBinding.AnonymousRegisteredSelectedHashBound

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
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

/-- Retain the actual evidence and the selected comparison flag on one public
SHA table. The checker runs after the original and selected replays. -/
noncomputable def registeredEvidenceSelectedAuditRun (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    ProbComp ((Option E × Logs honest) × Bool) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (do let out ← MultiUser.run keys
          (registeredReplayClient base I v parsed req source schema choose pre
            (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => [])
        (fun hit => (out,hit)) <$> checkSelectedComparisons
          (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
            p valid S T U V check out.1)
        ) (fun _ => none)

/-- The selected-audit flag is exactly the same-run audit covered by the
registered selected-collision birthday theorem. -/
theorem registeredEvidenceSelectedAuditRun_flag (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    (fun z => z.2) <$>
      registeredEvidenceSelectedAuditRun base I v parsed req source schema choose pre wallet encode
        p valid S T U V check =ᵈ
      (do let keys ← sampleHonestKeys honest
          let P := MultiUser.run keys
            (registeredReplayClient base I v parsed req source schema choose pre
              (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => [])
          Signing.Table.run (fun _ => $ᵗ BindingDigest)
            (P >>= fun z => checkSelectedComparisons
              (registeredComparisonList base I v parsed schema (fun n => (encode n).val)
                p valid S T U V check z.1)) (fun _ => none)) := by
  simp only [registeredEvidenceSelectedAuditRun, map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  simp only [Signing.Table.run, simulateQ_map, StateT.run_map, Functor.map_map,
    simulateQ_bind, StateT.run_bind, map_bind]
  exact EvalDistEq.rfl

/-- Erasing the selected checker leaves the exact registered evidence law.
The checker uses the same SHA table but its reads do not change the evidence. -/
theorem registeredEvidenceSelectedAuditRun_evidence (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool) :
    (fun z => z.1) <$>
      registeredEvidenceSelectedAuditRun base I v parsed req source schema choose pre wallet encode
        p valid S T U V check =ᵈ
      registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V := by
  simp only [registeredEvidenceSelectedAuditRun, registeredEvidenceRun, map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  let P := MultiUser.run keys
    (registeredReplayClient base I v parsed req source schema choose pre
      (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => [])
  have fixed (H : ByteArray → BindingDigest) :
      simulateQ (Signing.Table.fixed H)
        ((fun z => z.1) <$> (P >>= fun out =>
          (fun hit => (out,hit)) <$>
            checkSelectedComparisons (registeredComparisonList base I v parsed schema
              (fun n => (encode n).val) p valid S T U V check out.1))) =ᵈ
        simulateQ (Signing.Table.fixed H) P := by
    simp [simulateQ_map, simulateQ_bind, checkSelectedComparisons_fixed]
  have law := rawRun_law _ P (fun _ => none) fixed
  simpa only [P, Signing.Table.run, simulateQ_map, StateT.run_map,
    Functor.map_map, Function.comp_def] using law

/-- T3 on the actual registered evidence execution, with the selected
comparisons after the returned rows and before the public table is erased. -/
theorem registeredEvidenceSelectedAuditRun_le (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat)
    (check : I.PK → ByteArray → InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
    (qKeys qIssue h s r : Nat)
    (keysBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk n wire) (fun _ => True) r) :
    let reads := limbs * base.transfer.reps + 18 + nativePaQueries p
    let passes := passCount p limbs S T U V
    let m := 3 + 2 * limbs + 3 * Fintype.card (Option (PARoles p))
    let Q := ((qKeys+qIssue) + (passes*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)) + passes*s + 4*m
    Pr{let z ← (registeredEvidenceSelectedAuditRun base I v parsed req source schema choose pre wallet encode
      p valid S T U V check)}[z.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro reads passes m Q
  have flag := registeredEvidenceSelectedAuditRun_flag base I v parsed req source schema choose pre wallet encode
    p valid S T U V check
  have rate := flag.prEvent_eq (fun b => b = true)
  rw [prEvent_map] at rate
  rw [rate]
  exact registeredSelectedCollisions_le base I v parsed req source schema choose pre wallet
    (fun n => (encode n).val) p valid S T U V check qKeys qIssue h s r
    keysBound issueBound walletBound signBound sourceBound

end DeviceBinding.AnonymousEnrollment.Search
