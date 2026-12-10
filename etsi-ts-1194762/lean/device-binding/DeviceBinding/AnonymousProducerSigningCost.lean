-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPair

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L width limbs coreCount : Nat} {G1 PK State Nonce A : Type}

theorem mixedWallet_noSign (P : OracleComp MixedPublicReads A) :
    IsQueryBoundP (simulateQ (mixedWalletPort (honest := honest)) P) (fun q => baseCost Sum.isRight q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun r _ => ih r)
    rcases q with (n | key) | key <;> exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])

theorem walletCopy_budget (P : OracleComp (WalletClient honest) A)
    (cost : (WalletClient honest).Domain → Bool) (n : Nat)
    (budget : IsQueryBoundP P (fun q => cost q = true) n) :
    IsQueryBoundP (walletCopy P) (fun q => cost q = true) n := by
  refine budget.simulateQ_run_StateT_of_step (fun q logs => ?_) _
  rcases q with (i | ⟨who,msg⟩) | aux
  · simp only [walletRecord, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 (by intro h; simp [h])
  · change IsQueryBoundP (_ <$> ((WalletClient honest).query (.inl (.inr (who,msg))) : OracleComp (WalletClient honest) _)) _ _
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 (by intro h; simp [h])
  · simp only [walletRecord, StateT.run_lift, bind_pure_comp, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 (by intro h; simp [h])

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)

theorem prepareView_signBudget (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs) (pub : Fin honest → PublicKey)
    (s : Nat) (budget : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (prepareView I schema chooseControlled pre p read wallet pub)
      (fun q => baseCost Sum.isRight q = true) s := by
  unfold prepareView
  rw [← Nat.zero_add s]
  apply isQueryBoundP_bind (mixedWallet_noSign _)
  rintro ⟨(_ | setup),reads⟩ _
  · exact isQueryBoundP_pure _ _ _
  · rw [← Nat.zero_add s]
    apply isQueryBoundP_bind (mixedWallet_noSign _)
    intro nonce _
    apply isQueryBoundP_bind (m := 0) (walletCopy_budget _ _ s (indexedTapePass_signBudget _ _ s (budget _ _)))
    rintro ⟨pass,logs⟩ _
    exact isQueryBoundP_bind (m := 0) (Search.verifier_zero _) (fun _ _ => isQueryBoundP_pure _ _ 0)

variable (base : BbsEphRequest limbs coreCount L) (issuer : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs coreCount L base.transfer issuer base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v) (sch : Schema L base.transfer.bx limbs)
variable (encodeNonce : Nonce → ByteArray) (req : Profile → issuer.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → issuer.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (issue : issuer.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (parseTail : ByteArray → Option DeviceBindingTailBytes)

omit [SampleableType Nonce] in
theorem readPair_noSign (view : IndexedReplayView sch issuer.PK Nonce State BlsG1 honest controlled)
    (k : BindingDigest) (w : Prefix128) (wire : ByteArray) :
    IsQueryBoundP (readPair base issuer v parsed sch encodeNonce req full view k w wire)
      (fun q => baseCost Sum.isRight q = true) 0 := by
  unfold readPair
  dsimp only
  split
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (m := 0) (Search.verifier_zero _)
    rintro (_ | original) _
    · exact isQueryBoundP_pure _ _ _
    · apply isQueryBoundP_bind (m := 0) _ (fun reply _ => ?_)
      · have zero := Search.verifier_zero (honest := honest)
          (parsedReadback base req full issuer v parsed view.original.profile view.original.issuerKey
            (encodeNonce view.original.nonce) wire)
        apply zero.simulateQ_of_step
        · intro q counted
          rcases q with (n | sig) | aux <;> simp [baseCost] at counted
          exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
        · intro q free
          rcases q with b | (aux | addr)
          · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (free h).elim)
          · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (free h).elim)
          · simp only [Search.shakeStep]
            split
            · exact isQueryBoundP_pure _ _ _
            · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (free h).elim)
      · cases reply <;> exact isQueryBoundP_pure _ _ _

/-- Registration, local SHAKE, XMD expansion, the registered native observers and the
public scan cannot add a signing request. The total includes the retained first pass
and every one of the T subsequent trials. -/
theorem registeredPairProducer_signBudget (p : Profile) (T s : Nat) (pub : Fin honest → PublicKey)
    (budget : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (registeredPairProducer base issuer v parsed sch encodeNonce req full chooseControlled issue wallet
      parseTail p T pub) (fun q => nativeSignCost q = true) ((1+T)*s) := by
  apply clientProgram_signBudget
  unfold pairWallet
  rw [Nat.add_mul, Nat.one_mul]
  apply isQueryBoundP_bind (prepareView_signBudget _ _ _ _ _ p _ pub s budget)
  rintro (_ | ⟨view,reads⟩) _
  · exact isQueryBoundP_pure _ _ _
  · apply isQueryBoundP_bind (m := 0) (Search.retainedRetries_signBudget _ _ _ _ T s budget view)
    rintro (_ | ⟨k,prior,w,obs⟩) _
    · exact isQueryBoundP_pure _ _ _
    · exact readPair_noSign _ _ _ _ _ _ _ _ view k w obs.1.wire

end DeviceBinding.AnonymousEnrollment.MultiUser
