-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalClientRange
import DeviceBinding.ExteriorShakeTable
import DeviceBinding.AnonymousSearchCoupling

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open scoped Classical
open MultiUser
open Signing.Table (Spec fixed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {A W : Type}

/-- Retain all prior raw SHAKE answers, at both exterior and registered
addresses, while completing unseen registered words with independent draws. -/
def outsideWithPrior (initial : LocalShakeCache) (keys : Finset ByteArray) (ext : ↥keys → Prefix128) :=
  fun k => (initial k).getD (exteriorShakeTable keys ext k)

private theorem fullAt (initial : LocalShakeCache) (keys : Finset ByteArray) (ext : ↥keys → Prefix128) (d : DigestWords) :
    joinedShake (outsideWithPrior initial keys ext) (filled (initial ∘ ShakeProjection.address) d) =
      fun k => (initial k).getD (joinedShake (exteriorShakeTable keys ext) d k) := by
  funext k
  cases h : ShakeProjection.readAddress k with
  | none => simp [joinedShake,h,outsideWithPrior]
  | some root =>
    have eq := (ShakeProjection.readAddress_spec k root).1 h
    subst k
    simp [joinedShake,filled]

private theorem rawCovered (P : OracleComp ShakeProjection.RawShake A) (keys : Finset ByteArray) (initial : LocalShakeCache)
    (bound : IsQueryBoundP P (ReplayTable.outsideImage (Function.Embedding.subtype (· ∈ keys))) 0) :
    (do let ext ← $ᵗ (↥keys → Prefix128)
        let d ← drawWords
        simulateQ (fixed (joinedShake (outsideWithPrior initial keys ext) (filled (initial ∘ ShakeProjection.address) d))) P) =ᵈ
      Signing.Table.run (fun _ => $ᵗ Prefix128) P initial := by
  classical
  let e := Function.Embedding.subtype (· ∈ keys)
  obtain ⟨client,rfl⟩ := ReplayTable.exists_embedded_client e P bound
  let run (f : ↥keys → Prefix128) := simulateQ (fixed (FiniteTable.extending (initial ∘ e) f)) client
  let joined (z : DigestWords × (↥keys → Prefix128)) := fun k : ↥keys => joinedShake (exteriorShakeTable keys z.2) z.1 k.val
  have split := (exteriorShakeTable_uniform keys).bind_left run
  have sampler : drawWords =ᵈ ($ᵗ DigestWords) :=
    EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)
  have reduce (ext : ↥keys → Prefix128) (d : DigestWords) :
      simulateQ (fixed (joinedShake (outsideWithPrior initial keys ext) (filled (initial ∘ ShakeProjection.address) d)))
        (ReplayTable.embedProgram e client) = run (joined (d,ext)) := by
    rw [fullAt,ReplayTable.embedded_fixed]
    rfl
  simp only [reduce]
  apply EvalDistEq.trans (show ($ᵗ (↥keys → Prefix128) >>= fun ext => drawWords >>= fun d => run (joined (d,ext))) =ᵈ
      ($ᵗ (↥keys → Prefix128) >>= fun ext => ($ᵗ DigestWords) >>= fun d => run (joined (d,ext))) from
        _root_.EvalDistEq.bind_right _ fun ext => sampler.bind_left _)
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ (fun ext d => run (joined (d,ext)))).trans ?_
  have uniform := FiniteTable.uniformRun client (initial ∘ e)
  have lazy := congrArg (fun Q => Prod.fst <$> Q) (ReplayTable.embedProgram_run_state e (fun _ => $ᵗ Prefix128) client initial)
  have eq : Signing.Table.run (fun _ => $ᵗ Prefix128) client (initial ∘ e) =
      Signing.Table.run (fun _ => $ᵗ Prefix128) (ReplayTable.embedProgram e client) initial := by
    simp only [Functor.map_map] at lazy
    exact lazy.symm
  rw [← eq]
  refine EvalDistEq.trans ?_ uniform
  simpa only [SampleableType.uniformSample_prod_eq_bind DigestWords (↥keys → Prefix128),map_bind,map_pure,
    bind_assoc,pure_bind,bind_map_left,joined] using split

/-- All schedules in a finite family share a common finite list of exterior
addresses; its choice precedes the fresh digest and trial words. The real
lazy raw SHAKE trace retains the probabilistic client's own coins. -/
theorem nativeShakeCompletion [Finite W] (P : W → OracleComp ShakeProjection.RawShake A) (initial : LocalShakeCache) :
    ∃ keys : Finset ByteArray, ∀ w,
      (do let ext ← $ᵗ (↥keys → Prefix128)
          let d ← drawWords
          simulateQ (fixed (joinedShake (outsideWithPrior initial keys ext) (filled (initial ∘ ShakeProjection.address) d))) (P w)) =ᵈ
        Signing.Table.run (fun _ => $ᵗ Prefix128) (P w) initial := by
  classical
  let _ := Fintype.ofFinite W
  choose per covers using fun w => Signing.Table.finiteKeys (P w)
  let keys := ((Finset.univ : Finset W).toList.flatMap per).toFinset
  refine ⟨keys,fun w => rawCovered (P w) keys initial ?_⟩
  apply IsQueryBoundP.of_imp _ (covers w)
  rintro (n | k) bad
  · exact False.elim bad
  · simp only [Signing.Table.outside,decide_eq_true_eq]
    intro mem
    apply bad
    exact ⟨⟨k,List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨w,by simp,mem⟩)⟩,rfl⟩

end DeviceBinding.AnonymousEnrollment.Search
