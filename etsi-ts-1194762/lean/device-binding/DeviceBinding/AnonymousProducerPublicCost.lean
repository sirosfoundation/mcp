-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerSigningCost

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary

variable {honest controlled L limbs coreCount width : Nat} {G1 PK State Nonce A : Type}

/-- Count wallet SHA, SHAKE and XMD calls before expanding XMD into raw SHA. -/
abbrev publicCost (q : (WalletClient honest).Domain) : Bool := auxCost (fun _ => true) q

theorem indexedPublicBudget (P : OracleComp (WalletClient honest) A) (memo : IndexedMemo honest)
    (h : Nat) (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (indexedTapePass P memo) (fun q => publicCost q = true) h := by
  unfold indexedTapePass forwardTapePass
  rw [isQueryBoundP_map_iff]
  apply relay_auxBudget
  rw [isQueryBoundP_map_iff]
  apply relay_auxBudget
  rw [isQueryBoundP_map_iff]
  exact relay_auxBudget _ _ _ _ _ budget

theorem mixedPublicBudget (P : OracleComp MixedPublicReads A) (h : Nat)
    (budget : IsQueryBoundP P prefixHashQuery h) :
    IsQueryBoundP (simulateQ (mixedWalletPort (honest := honest)) P) (fun q => publicCost q = true) h := by
  apply budget.simulateQ_of_step
  · intro q counted
    rcases q with (n | key) | key <;> exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro q free
    rcases q with (n | key) | key
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [publicCost,auxCost])
    · exact (free trivial).elim
    · exact (free trivial).elim

theorem verifierPublicBudget (P : OracleComp VerifierReads A) (h : Nat)
    (budget : IsQueryBoundP P (fun _ => True) h) :
    IsQueryBoundP (simulateQ (Search.verifierPort (honest := honest)) P) (fun q => publicCost q = true) h := by
  apply budget.simulateQ_of_step
  · intro q _
    cases q <;> exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro q free
    exact (free trivial).elim

theorem patchedPublicBudget (P : OracleComp (WalletClient honest) A) (addr : ByteArray) (word : Prefix128)
    (h : Nat) (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (simulateQ (Search.shakeStep addr word) P) (fun q => publicCost q = true) h := by
  apply budget.simulateQ_of_step
  · rintro (b | (other | key)) _
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · simp only [Search.shakeStep]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · rintro (b | aux) free
    · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [publicCost,auxCost])
    · exact (free rfl).elim

theorem completeTrials_publicBudget (P : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (k : BindingDigest) (original : Prefix128) {T : Nat}
    (words : Fin T → Prefix128) (memo : IndexedMemo honest) (h : Nat)
    (budget : IsQueryBoundP P (fun q => publicCost q = true) h) :
    IsQueryBoundP (Search.completeTrials P accepted root k original words memo)
      (fun q => publicCost q = true) (T*h) := by
  rw [Search.completeTrials, isQueryBoundP_map_iff]
  induction T generalizing memo with
  | zero => exact isQueryBoundP_pure _ _ _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm (n*h) h]
    apply isQueryBoundP_bind (indexedPublicBudget _ _ h (patchedPublicBudget _ _ _ h budget))
    rintro ⟨⟨a,log⟩,next⟩ _
    dsimp only
    rw [bind_pure_comp, isQueryBoundP_map_iff]
    exact ih _ next

private theorem bindingReadBudget (parseTail : ByteArray → Option DeviceBindingTailBytes) (obs : Search.Observation G1 L limbs) :
    IsQueryBoundP (simulateQ (Search.verifierPort (honest := honest)) (Search.bindingRootRead parseTail obs))
      (fun q => publicCost q = true) 1 := by
  apply verifierPublicBudget
  unfold Search.bindingRootRead
  split
  · rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · exact isQueryBoundP_pure _ _ _

theorem observationReadBudget (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile)
    (pk : PK) (n : Nonce) (wire : ByteArray) (r : Nat)
    (budget : IsQueryBoundP (read p pk n wire) (fun _ => True) r) :
    IsQueryBoundP (Search.observationRead read p pk n wire) (fun _ => True) (r+1) := by
  apply isQueryBoundP_bind budget
  rintro (_ | acc) _
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

private theorem rootedBudget (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (parseTail : ByteArray → Option DeviceBindingTailBytes)
    (h r : Nat) (p : Profile) (pk : PK) (st : State) (n : Nonce)
    (walletBound : IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (readBound : ∀ wire, IsQueryBoundP (read p pk n wire) (fun _ => True) r) :
    IsQueryBoundP (Search.rootedWallet (Search.observedWallet (wallet st n) read p pk n) parseTail)
      (fun q => publicCost q = true) ((h+(r+1))+1) := by
  apply isQueryBoundP_bind
  · exact isQueryBoundP_bind walletBound fun wire _ =>
      verifierPublicBudget _ _ (observationReadBudget _ _ _ _ wire r (readBound wire))
  · intro obs _
    rw [isQueryBoundP_map_iff]
    exact bindingReadBudget _ _

variable {schema : Schema L width limbs}
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (read : Mode1Reader PK Nonce G1 L limbs) (parseTail : ByteArray → Option DeviceBindingTailBytes)

theorem retainedRetries_publicBudget (view : IndexedReplayView schema PK Nonce State G1 honest controlled)
    (pin : IndexedReplayView schema PK Nonce State G1 honest controlled → ByteArray → Bool)
    (T h r : Nat) (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (readBound : ∀ p pk n wire, IsQueryBoundP (read p pk n wire) (fun _ => True) r) :
    IsQueryBoundP (Search.retainedRetries read wallet parseTail pin T view)
      (fun q => publicCost q = true) (1 + (1 + T*((h+(r+1))+1))) := by
  unfold Search.retainedRetries
  dsimp only
  apply isQueryBoundP_bind (bindingReadBudget _ _)
  rintro (_ | k) _
  · exact isQueryBoundP_pure _ _ _
  · dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    · apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      intro word _
      rw [← Nat.zero_add (T*_)]
      apply isQueryBoundP_bind
      · apply IsQueryBoundP.simulateQ_of_step (isQueryBoundP_false _ 0)
        · intro _ hf
          exact hf.elim
        · intro q _
          exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [publicCost,auxCost])
      · intro words _
        apply isQueryBoundP_bind (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
        exact completeTrials_publicBudget _ _ _ _ word words view.memo _ (rootedBudget _ _ _ h r _ _ _ _
          (walletBound _ _) (readBound _ _ _))

end DeviceBinding.AnonymousEnrollment.MultiUser
