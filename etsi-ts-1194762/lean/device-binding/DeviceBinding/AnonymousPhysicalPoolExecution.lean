-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousFiniteUniformRun

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Signing.Table (Spec run fixed)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {n reps T U V : Nat} {A : Type}

def registeredEmbedding (keys : Finset ByteArray) (reps T U V : Nat) :
    (↥keys ⊕ PoolIndex reps T U V) ↪ ByteArray :=
  let narrow : (↥keys ⊕ PoolIndex reps T U V) ↪ (ByteArray ⊕ PoolIndex reps T U V) :=
    ⟨Sum.map Subtype.val id, by
      intro i j eq
      cases i <;> cases j <;> simp_all⟩
  narrow.trans (basePoolEmbedding reps T U V)

theorem conditionalPhysicalPoolExecution (fits : n*reps ≤ 65536) (keys : Finset ByteArray)
    (initial : Cache) (c : Cache)
    (P : OracleComp (Spec (↥keys ⊕ PoolIndex reps T U V) BindingDigest) A)
    (base : ∀ k : ↥keys, initial (replayAddress 0 k.val) = c k.val)
    (pools : ∀ i : PoolIndex reps T U V, initial (poolByte i) = none) :
    (do let values ← $ᵗ (SearchCoins reps T U × (Fin V → BindingDigest))
        let z ← $ᵗ (BbsWorldDraw n reps keys)
        let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
        simulateQ (fixed (partnerSHA c ext (z.1.2,z.1.1,values.1,values.2) ∘
          registeredByte keys reps T U V)) P) =ᵈ
      run (fun _ => $ᵗ BindingDigest) (ReplayTable.embedProgram (registeredEmbedding keys reps T U V) P) initial := by
  let e := registeredEmbedding keys reps T U V
  have law := (conditionalPhysicalPoolLaw (T := T) (U := U) (V := V) fits keys c).bind_left
    (fun f => simulateQ (fixed f) P)
  simp only [bind_assoc,pure_bind,bind_map_left] at law
  refine law.trans ?_
  have eq (f : (↥keys ⊕ PoolIndex reps T U V) → BindingDigest) :
      applyBasePrefix c f = FiniteTable.extending (ReplayTable.pullback e initial) f := by
    funext j
    cases j with
    | inl k =>
      change (c k.val).getD _ = (initial (replayAddress 0 k.val)).getD _
      rw [base]
    | inr i =>
      change _ = (initial (poolByte i)).getD (f (.inr i))
      rw [pools]
      rfl
  simp_rw [eq]
  refine (FiniteTable.uniformRun P (ReplayTable.pullback e initial)).trans ?_
  have physical := congrArg (fun p => Prod.fst <$> p)
    (ReplayTable.embedProgram_run_state e (fun _ => $ᵗ BindingDigest) P initial)
  have same : run (fun _ => $ᵗ BindingDigest) (ReplayTable.embedProgram e P) initial =
      run (fun _ => $ᵗ BindingDigest) P (ReplayTable.pullback e initial) := by
    simpa only [run,Functor.map_map,Function.comp_def] using physical
  rw [same]

end DeviceBinding.AnonymousEnrollment
