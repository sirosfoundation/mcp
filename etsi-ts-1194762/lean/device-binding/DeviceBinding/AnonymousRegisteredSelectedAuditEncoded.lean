-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedSelectedAudit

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

private theorem selectedAuditCoins_shaFree {A : Type} (P : ProbComp A) :
    IsQueryBoundP (liftComp P (Ports honest)) (fun q => q.isRight = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun r _ => ih r)

/-- SHA budget for the registered producer at exactly the nonce bytes it
passes to the source. It does not quantify over arbitrary ByteArray nonces. -/
theorem registeredReplayClient_shaBudget_encoded (p : Profile) (S T U V : Nat)
    (pub : Fin honest → PublicKey) (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk (n : Nonce) wire,
      IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    let reads := limbs*base.transfer.reps+18+nativePaQueries p
    IsQueryBoundP (registeredReplayClient base I v parsed req source schema choose pre
      (fun n => (encode n).val) wallet p S T U V pub) (fun q => q.isRight = true)
      ((qKeys+qIssue)+(passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)) := by
  intro reads
  unfold registeredReplayClient
  apply isQueryBoundP_bind (registeredPrefixPorts_shaBudget I schema choose pre (Nonce := Nonce) pub
    qKeys qIssue keyBound issueBound)
  rintro ⟨_ | ⟨st,n,prior⟩,shake⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [← Nat.zero_add (passCount p limbs S T U V*(3*(h+2*r+reads+2)+s)+fieldRoleCount p*U)]
    apply isQueryBoundP_bind (selectedAuditCoins_shaFree (honest := honest) _)
    intro words _
    exact isQueryBoundP_bind (m := 0) (registeredRows_shaBudget base I v parsed req source p
      st.issuerKey (encode n).val (wallet st.walletState n) S T U V words shake _ h s r reads
      (walletBound st.walletState n) (signBound st.walletState n) (sourceBound st.issuerKey n)
      (registeredVerifierReads_publicBudget base.pedersen v parsed))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The T3 selected-audit birthday charge under the frozen encoded-nonce
source contract. The audited run has the actual evidence marginal. -/
theorem registeredEvidenceSelectedAuditRun_le_encoded (p : Profile) (valid : base.transfer.Valid)
    (S T U V : Nat)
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
    Pr{let z ← (registeredEvidenceSelectedAuditRun base I v parsed req source schema choose pre wallet encode
      p valid S T U V check)}[z.2 = true] ≤
      ((Q*(Q-1)/2 : Nat) : ENNReal) * (2*(2^256 : ENNReal)⁻¹) := by
  intro reads passes m Q
  have flag := registeredEvidenceSelectedAuditRun_flag base I v parsed req source schema choose pre wallet encode
    p valid S T U V check
  have rate := flag.prEvent_eq (fun b => b = true)
  rw [prEvent_map] at rate
  rw [rate]
  apply prEvent_bind_le_of_forall_le
  intro keys
  let pub := honestPublicKey ∘ keys
  have sha := registeredReplayClient_shaBudget_encoded base I v parsed req source schema choose pre wallet
    encode p S T U V pub qKeys qIssue h s r (keysBound pub) issueBound walletBound signBound sourceBound
  have sigs := registeredReplayClient_signBudget base I schema v parsed req source choose pre wallet
    (fun n => (encode n).val) p S T U V pub s signBound
  have rawCost := run_challengerShaBudget keys _ (fun _ => []) _ _ sha sigs
  apply selectedComparisons_birthday _ _ _ _
  · apply IsQueryBoundP.of_imp _ rawCost
    intro q hq
    cases q <;> simp_all [rawShaQuery]
  · intro z _
    exact registeredComparisonList_length base I v parsed schema (fun n => (encode n).val)
      p valid S T U V check z.1

end DeviceBinding.AnonymousEnrollment.Search
