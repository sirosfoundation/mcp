-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetProducer
import DeviceBinding.AnonymousProducerPublicCost

/-! # Count the raw public reads of the frozen original's ordinary wallet -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest : Nat} {A : Type}

private theorem embeddedCoins_bound (P : ProbComp A) :
    IsQueryBoundP (embed (Aux := ByteArray →ₒ Prefix128) (liftComp P (Signing.DigestReplay.Spec ByteArray))) prefixHashQuery 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [embed]
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_query]
    change IsQueryBoundP ((MixedPublicReads.query (.inl (.inl q)) : OracleComp MixedPublicReads (unifSpec.Range q)) >>= fun r =>
      embed (liftComp (cont r) (Signing.DigestReplay.Spec ByteArray))) prefixHashQuery 0
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [prefixHashQuery]))
      (fun r _ => ih r)

private theorem walletStep_bound (secrets : Fin honest → EnrollmentSecret) (q : (WalletClient honest).Domain)
    (logs : Logs honest) :
    IsQueryBoundP ((walletStep secrets q).run logs) prefixHashQuery
      ((if publicCost q = true then 3 else 0) + (if baseCost Sum.isRight q = true then 1 else 0)) := by
  rcases q with (n | ⟨who,msg⟩) | ((k | ⟨dst,msg⟩) | k)
  · simp only [walletStep, StateT.run_lift, publicCost, auxCost, baseCost, Sum.isRight, Bool.false_eq_true,
      ↓reduceIte, Nat.zero_add]
    exact isQueryBoundP_bind (n := 0) (m := 0) ((isQueryBoundP_query_iff _ _ 0).2 (by simp [prefixHashQuery]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [walletStep, StateT.run, Signing.DigestReplay.impl, embed, simulateQ_bind,
      simulateQ_pure, bind_assoc, pure_bind, publicCost, auxCost, baseCost, Sum.isRight,
      Bool.false_eq_true, ↓reduceIte, Nat.zero_add, simulateQ_spec_query]
    apply isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro digest _
    change BindingDigest at digest
    generalize Signing.randomizedSign p256XModOrder p256Generator (secrets who).val
      (InnerDigestSigning.p256Representative digest) = sign
    exact isQueryBoundP_bind (n := 0) (m := 0) (embeddedCoins_bound sign) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · change IsQueryBoundP ((MixedPublicReads.query (.inl (.inr k)) : OracleComp MixedPublicReads BindingDigest) >>=
      fun r => pure (r,logs)) prefixHashQuery 3
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 3).2 (fun _ => Nat.succ_pos 2))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [walletStep, StateT.run_lift, publicCost, auxCost, baseCost, Bool.false_eq_true,
      ↓reduceIte, Nat.add_zero]
    apply isQueryBoundP_bind (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ 0)
    simp only [embed, nativeExpand, expand, raw, simulateQ_map, isQueryBoundP_map_iff,
      simulateQ_bind, simulateQ_pure, simulateQ_spec_query]
    apply isQueryBoundP_bind (n := 1) (m := 2) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro a _
    apply isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro b _
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · change IsQueryBoundP ((MixedPublicReads.query (.inr k) : OracleComp MixedPublicReads Prefix128) >>=
      fun r => pure (r,logs)) prefixHashQuery 3
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 3).2 (fun _ => Nat.succ_pos 2))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The frozen original expands logical XMD reads to three SHA calls and
charges one additional ordinary SHA call per physical signer request. -/
theorem runWallet_hashBudget (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (h s : Nat) (publicBound : IsQueryBoundP P (fun t => publicCost t = true) h)
    (signBound : IsQueryBoundP P (fun t => baseCost Sum.isRight t = true) s) (logs : Logs honest) :
    IsQueryBoundP (runWallet keys P logs) prefixHashQuery (3*h+s) := by
  unfold runWallet
  induction P using OracleComp.inductionOn generalizing h s logs with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at publicBound signBound
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have total : ((if publicCost q = true then 3 else 0) + (if baseCost Sum.isRight q = true then 1 else 0)) +
        (3 * (if publicCost q = true then h - 1 else h) + (if baseCost Sum.isRight q = true then s - 1 else s)) =
        3*h+s := by
      have hPos : publicCost q = true → 0 < h := fun hp => publicBound.1.resolve_left (fun hn => hn hp)
      have sPos : baseCost Sum.isRight q = true → 0 < s := fun hs => signBound.1.resolve_left (fun hn => hn hs)
      by_cases hp : publicCost q = true <;> by_cases hs : baseCost Sum.isRight q = true <;>
        simp [hp, hs] at hPos sPos ⊢ <;> omega
    rw [← total]
    exact isQueryBoundP_bind (walletStep_bound keys q logs)
      (fun z _ => ih z.1 _ _ (publicBound.2 z.1) (signBound.2 z.1) z.2)

variable {controlled L limbs coreCount : Nat} {State Nonce : Type} [SampleableType Nonce]

/-- SHAKE pin allowance at the registered physical producer's own initial
root. The only post-nonce caps are the caller's wallet and source-verifier
budgets, and the two exact SHA queries made by the original root read. -/
theorem registeredPhysicalRooted_pin_le (base : BbsEphRequest limbs coreCount L)
    (I : Issuer BLSScalar BlsG1 L) (schema : Schema L base.transfer.bx limbs)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (request : Profile → I.PK → ByteArray → AnnexPresentationRequest)
    (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
    (sameNonce : ∀ p pk n, (request p pk (encode n).val).nonce = (encode n).val)
    (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (p : Profile) (tail : ByteArray → Option DeviceBindingTailBytes)
    (qKeys qIssue h s qSource : Nat)
    (keyBound : ∀ keys, IsQueryBoundP (choose keys) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (publicBound : ∀ st n, IsQueryBoundP (wallet st n) (fun t => publicCost t = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun t => baseCost Sum.isRight t = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (full p pk (encode n).val wire) (fun _ => True) qSource)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let reader : Mode1Reader I.PK Nonce BlsG1 L limbs :=
      fun p pk n wire => registeredMode1Reader base request full p pk (encode n).val wire
    Pr{let z ← runMixedPublic (physicalRootedOriginal I schema choose pre wallet p reader tail) (fun _ => none)}[
      ∃ n obs root word reads, z = some ((n, obs, some root), reads) ∧
        PrefixHashRead.shakeRootAt reads root = some word] ≤
    (↑(qKeys + qIssue) : ℝ≥0∞) * ν + (↑(3*h+s+qSource+2) : ℝ≥0∞) *
      (((9 * (qKeys + qIssue) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  intro reader
  refine physicalRootedOriginal_pin_le I schema choose pre wallet p reader tail base.transfer.reps
    qKeys qIssue (3*h+s) qSource encode encodeInj
    (registeredMode1Reader_keepsNonce base encode request full sameNonce) keyBound issueBound ?_ ?_ ν point
  · intro st n
    exact runWallet_hashBudget st.secrets _ h s (publicBound st.walletState n) (signBound st.walletState n) _
  · intro pk n wire
    change IsQueryBoundP (registeredMode1Reader base request full p pk (encode n).val wire) (fun _ => True) qSource
    rw [registeredMode1Reader, isQueryBoundP_map_iff]
    exact sourceBound pk n wire

end DeviceBinding.AnonymousEnrollment.MultiUser
