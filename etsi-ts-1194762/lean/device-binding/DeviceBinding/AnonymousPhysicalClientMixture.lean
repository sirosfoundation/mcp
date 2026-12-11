-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousScheduleAddressRange
import DeviceBinding.AnonymousSearchRegisteredRun

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Signing.Table (Spec fixed run)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {A : Type} {n reps T U V : Nat}

private theorem orderDraws (keys : Finset ByteArray)
    (P : (↥keys → BindingDigest) → Search.PartnerCoins n reps T U V → ProbComp A) :
    (do let values ← $ᵗ (SearchCoins reps T U × (Fin V → BindingDigest))
        let z ← $ᵗ (BbsWorldDraw n reps keys)
        P z.2 (z.1.2,z.1.1,values.1,values.2)) =ᵈ
      (do let ext ← $ᵗ (↥keys → BindingDigest)
          let x ← Search.samplePartnerCoins n reps T U V
          P ext x) := by
  let E := ↥keys → BindingDigest
  let X := Search.PartnerCoins n reps T U V
  let D := SearchCoins reps T U × (Fin V → BindingDigest)
  let W := BbsWorldDraw n reps keys
  let perm : (D × W) ≃ E × X :=
    ⟨fun z => (z.2.2,z.2.1.2,z.2.1.1,z.1.1,z.1.2),
      fun z => ((z.2.2.2.1,z.2.2.2.2),((z.2.2.1,z.2.1),z.1)),fun _ => rfl,fun _ => rfl⟩
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective perm.bijective).bind_left
    (fun z => P z.1 z.2)
  simp only [SampleableType.uniformSample_prod_eq_bind D W,SampleableType.uniformSample_prod_eq_bind E X,
    bind_assoc,bind_map_left,pure_bind] at law
  refine law.trans ?_
  apply _root_.EvalDistEq.bind_right
  intro ext
  change (($ᵗ (Search.PartnerCoins n reps T U V)) >>= P ext) =ᵈ _
  simp only [Search.PartnerCoins,Search.samplePartnerCoins,Search.drawSeeds,
    SampleableType.uniformSample_prod_eq_bind SeedTable (World n reps × SearchCoins reps T U × (Fin V → BindingDigest)),
    SampleableType.uniformSample_prod_eq_bind (World n reps) (SearchCoins reps T U × (Fin V → BindingDigest)),
    SampleableType.uniformSample_prod_eq_bind (SearchCoins reps T U) (Fin V → BindingDigest),bind_assoc,pure_bind]
  have seeds : ($ᵗ SeedTable) =ᵈ Search.drawSeeds :=
    EvalDistEq.of_evalDist_eq (SampleableType.evalDist_uniformSample_inst_irrel _ _)
  exact seeds.bind_left _

/-- The extension is drawn independently of all partner coins. Thus a bound
uniform over the fixed exterior table applies to the actual physical client. -/
theorem physicalClient_mixture (fits : n*reps ≤ 65536) (initial c : Cache) (P : OracleComp Raw A)
    (bounded : IsQueryBoundP P (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0)
    (base : ∀ k, initial (replayAddress 0 k) = c k)
    (pools : ∀ i : PoolIndex reps T U V, initial (poolByte i) = none) :
    ∃ keys : Finset ByteArray,
      (do let ext ← $ᵗ (↥keys → BindingDigest)
          let x ← Search.samplePartnerCoins n reps T U V
          simulateQ (fixed (partnerSHA c (fun k => if h : k ∈ keys then ext ⟨k,h⟩ else 0) x)) P) =ᵈ
        run (fun _ => $ᵗ BindingDigest) P initial := by
  obtain ⟨keys,law⟩ := conditionalPhysicalClient fits initial c P bounded base pools
  exact ⟨keys,(orderDraws keys (fun ext x => simulateQ (fixed (partnerSHA c
    (fun k => if h : k ∈ keys then ext ⟨k,h⟩ else 0) x)) P)).symm.trans law⟩

end DeviceBinding.AnonymousEnrollment
