-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalTrialEquations
import DeviceBinding.BbsPublicExecution

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Search (PartnerCoins fillSHA)
set_option maxRecDepth 8192

private theorem fill_twice (c : Cache) (ext : ByteArray → BindingDigest) :
    fillSHA c (fillSHA c ext) = fillSHA c ext := by
  funext k
  cases h : c k <;> simp [fillSHA,h]

private theorem base_at_keys {n reps T U V : Nat} (fits : n*reps ≤ 65536) (keys : Finset ByteArray)
    (c : Cache) (z : BbsWorldDraw n reps keys) (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) :
    let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
    ∀ k : ↥keys, partnerSHA c ext (z.1.2,z.1.1,xs,ys) (replayAddress 0 k.val) =
      (c k.val).getD (bbsPublicFunction z k.val) := by
  intro ext k
  have original := congrFun (partnerSHA_original c ext (z.1.2,z.1.1,xs,ys)) k.val
  change _ = (fillSHA c (bbsPublicFunction z)) k.val
  refine original.trans ?_
  unfold originalPartnerTable bbsPublicFunction
  dsimp only [Prod.fst,Prod.snd]
  rw [Search.fillWorld_sha fits,Search.fillWorld_sha fits,fill_twice]

/-- On every finite logical footprint, physical base bytes have exactly the
uniform SHA law extended by the recorded prefix. The same physical table
also returns the specified independent trial words. -/
theorem conditionalPhysicalBaseLaw {n reps T U V : Nat} (fits : n*reps ≤ 65536) (keys : Finset ByteArray)
    (c : Cache) (xs : SearchCoins reps T U) (ys : Fin V → BindingDigest) :
    (fun z : BbsWorldDraw n reps keys =>
      let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
      fun k : ↥keys => partnerSHA c ext (z.1.2,z.1.1,xs,ys) (replayAddress 0 k.val)) <$>
        ($ᵗ (BbsWorldDraw n reps keys)) =ᵈ
      (fun f (k : ↥keys) => (c k.val).getD (f k)) <$> ($ᵗ (↥keys → BindingDigest)) := by
  let applyPrefix := fun (f : ↥keys → BindingDigest) (k : ↥keys) => (c k.val).getD (f k)
  have old := (bbsPublicTable_uniform fits keys).map applyPrefix
  rw [Functor.map_map] at old
  have fn : (fun z : BbsWorldDraw n reps keys =>
      let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
      fun k : ↥keys => partnerSHA c ext (z.1.2,z.1.1,xs,ys) (replayAddress 0 k.val)) =
    applyPrefix ∘ (fun z k => bbsPublicFunction z k.val) := by
    funext z k
    exact base_at_keys fits keys c z xs ys k
  rw [fn]
  exact old

end DeviceBinding.AnonymousEnrollment
