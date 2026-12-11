-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalPartnerLaw

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Search (PartnerCoins fillSHA)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {n reps T U V : Nat}

private theorem pureAgree {B : Type} {a b : B} (h : a = b) : (pure a : ProbComp B) =ᵈ (pure b : ProbComp B) := by
  rw [h]

def registeredByte (keys : Finset ByteArray) (reps T U V : Nat) :
    (↥keys ⊕ PoolIndex reps T U V) → ByteArray :=
  Sum.elim (fun k => replayAddress 0 k.val) poolByte

def applyBasePrefix {keys : Finset ByteArray} {reps T U V : Nat} (c : Cache)
    (f : (↥keys ⊕ PoolIndex reps T U V) → BindingDigest) :
    (↥keys ⊕ PoolIndex reps T U V) → BindingDigest
  | .inl k => (c k.val).getD (f (.inl k))
  | .inr j => f (.inr j)

/-- Joint law of every physical byte the client can query on a finite base
footprint, including signature-message reads, and all three trial pools.
Only base addresses may have been filled during registration. -/
theorem conditionalPhysicalPoolLaw (fits : n*reps ≤ 65536) (keys : Finset ByteArray)
    (c : Cache) :
    (do let values ← $ᵗ (SearchCoins reps T U × (Fin V → BindingDigest))
        let z ← $ᵗ (BbsWorldDraw n reps keys)
        let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
        pure (partnerSHA c ext (z.1.2,z.1.1,values.1,values.2) ∘ registeredByte keys reps T U V)) =ᵈ
      applyBasePrefix c <$> ($ᵗ ((↥keys ⊕ PoolIndex reps T U V) → BindingDigest)) := by
  let e := basePoolTable (↥keys) reps T U V
  have inv := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.symm.bijective).map
    (applyBasePrefix (keys := keys) (reps := reps) (T := T) (U := U) (V := V) c)
  rw [Functor.map_map,SampleableType.uniformSample_prod_eq_bind, map_bind] at inv
  simp only [map_bind,map_pure] at inv
  refine EvalDistEq.trans ?_ inv
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _)
  apply _root_.EvalDistEq.bind_right
  intro vals
  let rebuild := fun (f : ↥keys → BindingDigest) => e.symm (f,vals)
  have reduced := (conditionalPhysicalBaseLaw (T := T) (U := U) (V := V) fits keys c vals.1 vals.2).map rebuild
  simp only [Functor.map_map] at reduced
  refine EvalDistEq.trans ?_ (reduced.trans ?_)
  · rw [← bind_pure_comp]
    apply _root_.EvalDistEq.bind_right
    intro z
    let ext : ByteArray → BindingDigest := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
    let raw := fillSHA c (originalPartnerTable c ext (z.1.2,z.1.1,vals.1,vals.2))
    apply pureAgree
    funext k
    rcases k with k | ⟨i,t⟩ | i | i
    · rfl
    · exact physicalPartnerTable_transfer raw ext vals.1 vals.2 i t
    · exact physicalPartnerTable_field raw ext vals.1 vals.2 i
    · exact physicalPartnerTable_bbs raw ext vals.1 vals.2 i
  · rw [← bind_pure_comp]
    apply _root_.EvalDistEq.bind_right
    intro f
    apply pureAgree
    funext k
    cases k <;> rfl

end DeviceBinding.AnonymousEnrollment
