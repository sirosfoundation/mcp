-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchFinalCoupling
import DeviceBinding.AnonymousProducerPublicCost

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon
open SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest : Nat} {A : Type}

private theorem nativeSeed_step_budget (shake : ByteArray → Prefix128) (q : (WalletClient honest).Domain) :
    IsQueryBoundP (nativeAt shake q) (fun u => signedSeedCost u = true)
      ((if publicCost q = true then 3 else 0) + (if baseCost Sum.isRight q = true then 1 else 0)) := by
  rcases q with (n | req) | ((k | ⟨dst,msg⟩) | k)
  · exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [signedSeedCost])
  · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · exact (isQueryBoundP_query_iff _ _ 3).2 (fun _ => Nat.succ_pos 2)
  · simp only [nativeAt, nativeExpand, expand, raw, rawNativePort, simulateQ_map, isQueryBoundP_map_iff,
      simulateQ_bind, simulateQ_spec_query, publicCost, auxCost, baseCost, Bool.false_eq_true, ↓reduceIte]
    apply isQueryBoundP_bind (n := 1) (m := 2) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro a _
    apply isQueryBoundP_bind (n := 1) (m := 1) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
    intro b _
    exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  · exact isQueryBoundP_pure _ _ _

/-- Under a fixed SHAKE table, each wallet public query contributes at
most three native SHA calls, and each signature contributes one. -/
theorem nativeWallet_signedSeedBudget (P : OracleComp (WalletClient honest) A)
    (shake : ByteArray → Prefix128) (h s : Nat)
    (publicBound : IsQueryBoundP P (fun q => publicCost q = true) h)
    (signBound : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (simulateQ (nativeAt shake) P) (fun t => signedSeedCost t = true) (3*h+s) := by
  induction P using OracleComp.inductionOn generalizing h s with
  | pure _ => simp
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at publicBound signBound
    rw [simulateQ_bind, simulateQ_spec_query]
    have total : ((if publicCost q = true then 3 else 0) + (if baseCost Sum.isRight q = true then 1 else 0)) +
        (3 * (if publicCost q = true then h - 1 else h) + (if baseCost Sum.isRight q = true then s - 1 else s)) =
        3*h+s := by
      have hPos : publicCost q = true → 0 < h := fun hp => publicBound.1.resolve_left (fun hn => hn hp)
      have sPos : baseCost Sum.isRight q = true → 0 < s := fun hs => signBound.1.resolve_left (fun hn => hn hs)
      by_cases hp : publicCost q = true <;> by_cases hs : baseCost Sum.isRight q = true <;>
        simp [hp, hs] at hPos sPos ⊢ <;> omega
    rw [← total]
    exact isQueryBoundP_bind (nativeSeed_step_budget shake q) (fun z _ =>
      ih z _ _ (publicBound.2 z) (signBound.2 z))

end DeviceBinding.AnonymousEnrollment.Search
