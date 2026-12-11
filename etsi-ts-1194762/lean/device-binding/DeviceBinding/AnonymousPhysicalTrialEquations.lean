-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalPartnerWorld

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.AuxiliaryTransfer (joined)
open Search (PartnerCoins fillSHA fillWorld fillSeeds)
variable {n reps T U V : Nat}

def originalPartnerTable (c : Cache) (outside : ByteArray → BindingDigest)
    (x : PartnerCoins n reps T U V) :=
  sha (bbsOutside (fillSHA c outside) x.1) x.2.1

noncomputable def partnerSHA (c : Cache) (outside : ByteArray → BindingDigest)
    (x : PartnerCoins n reps T U V) :=
  physicalPartnerTable (fillSHA c (originalPartnerTable c outside x)) outside x.2.2.1 x.2.2.2

theorem partnerSHA_original (c : Cache) (outside : ByteArray → BindingDigest) (x : PartnerCoins n reps T U V) :
    partnerSHA c outside x ∘ replayAddress 0 = fillSHA c (originalPartnerTable c outside x) :=
  physicalPartnerTable_base _ _ _ _

theorem partnerSHA_transfer (fits : n*reps ≤ 65536) (c : Cache) (outside : ByteArray → BindingDigest)
    (x : PartnerCoins n reps T U V) (root : BindingDigest) (j : Fin n) (i : Fin T)
    (fresh : ∀ t : Fin reps, c (transferAddress root j t) = none) :
    partnerSHA c outside x ∘ transferPoolRoute (reps := reps) i root j =
      fillSHA c (sha (bbsOutside (fillSHA c outside) x.1)
        (transferWorld x.2.1 root j (x.2.2.1.1 i))) := by
  let H := partnerSHA c outside x
  have original := (partnerSHA_original c outside x).symm
  unfold originalPartnerTable at original
  rw [Search.fillWorld_sha fits] at original
  rw [Search.fillWorld_sha fits,Search.fillWorld_transfer _ _ _ _ _ fresh]
  have trial : (fun t : Fin reps => H (poolKey 0 i t)) = x.2.2.1.1 i := by
    funext t
    exact physicalPartnerTable_transfer _ _ _ _ i t
  exact (trial ▸ transferPoolRoute_exact H _ _ original i root j).symm

private theorem scalarTable (c : Cache) (outside : ByteArray → BindingDigest) (x : PartnerCoins n reps T U V)
    (family i : Nat) (k : ByteArray) (value : BindingDigest)
    (hit : partnerSHA c outside x (poolKey family i 0) = value) (fresh : c k = none) :
    partnerSHA c outside x ∘ scalarPoolRoute family i k =
      fillSHA c (Function.update (originalPartnerTable c outside x) k value) := by
  rw [Search.fillSHA_update c _ _ _ fresh]
  funext m
  by_cases same : m = k
  · subst m
    simpa [scalarPoolRoute] using hit
  · simpa [scalarPoolRoute,same,Function.update_of_ne] using congrFun (partnerSHA_original c outside x) m

theorem partnerSHA_field (fits : n*reps ≤ 65536) (c : Cache) (outside : ByteArray → BindingDigest)
    (x : PartnerCoins n reps T U V) (root : BindingDigest) (r : Option SMRound) (i : Fin U)
    (fresh : c (firstAddress (originalPartnerTable c outside x) (roleInput r root) (roleDST r)) = none) :
    let H := partnerSHA c outside x
    let rem := bbsOutside (fillSHA c outside) x.1
    H ∘ scalarPoolRoute 1 i (firstAddress (H ∘ replayAddress 0) (roleInput r root) (roleDST r)) =
      fillSHA c (sha rem (fieldWorld rem x.2.1 root r (x.2.2.1.2 i))) := by
  intro H rem
  have tag : roleDST r ∈ publicXmdTags := by
    cases r <;> apply List.mem_append_right <;> apply List.mem_map.mpr <;> exact ⟨_,List.mem_finRange _,rfl⟩
  have addr := Search.fillWorld_firstAddress fits c outside x.1 x.2.1 (roleInput r root) (roleDST r) tag
  change firstAddress (fillSHA c (originalPartnerTable c outside x)) (roleInput r root) (roleDST r) =
    firstAddress (originalPartnerTable c outside x) (roleInput r root) (roleDST r) at addr
  rw [show H ∘ replayAddress 0 = _ from partnerSHA_original c outside x,addr,
    show sha rem (fieldWorld rem x.2.1 root r (x.2.2.1.2 i)) = _ from
      fill_at_address fits rem x.2.1 r (roleInput r root) (x.2.2.1.2 i)]
  exact scalarTable c outside x 1 i _ _ (physicalPartnerTable_field _ _ _ _ i) fresh

theorem partnerSHA_bbs (fits : n*reps ≤ 65536) (c : Cache) (outside : ByteArray → BindingDigest)
    (x : PartnerCoins n reps T U V) (seed : BindingDigest) (i : Fin V)
    (fresh : c (blockKey seed.val 1 bbsTag) = none) :
    partnerSHA c outside x ∘ scalarPoolRoute 2 i (blockKey seed.val 1 bbsTag) =
      fillSHA c (sha (bbsOutside (fillSHA c outside) (Function.update x.1 seed (x.2.2.2 i))) x.2.1) := by
  rw [bbsSibling_hash_update fits]
  exact scalarTable c outside x 2 i _ _ (physicalPartnerTable_bbs _ _ _ _ i) fresh

end DeviceBinding.AnonymousEnrollment
