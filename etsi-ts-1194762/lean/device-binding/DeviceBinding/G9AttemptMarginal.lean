-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9WireCosts
import DeviceBinding.G9PhysicalMarginal

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.FourEntry SharedShaReplay.ShakeFork
open SharedShaReplay.FourEntry.PublicFour SharedShaReplay.FourEntry.PublicFour.FieldCells

open SharedShaReplay.AuxiliaryTransfer SharedShaReplay.AuxiliaryCommon

variable {b n : ℕ} {A : Type} (C : Cover b) (number : Coordinate b ≃ Fin n)
  (msg : A → Fin 3 → ByteArray) (dev : DigestWords → A → DeviceFrame)
  (P : DigestWords → OracleComp RawSHA A)

def fullKeys (cfg : DeviceConfig) : Finset ByteArray :=
  recoveryKeys C number msg dev P cfg ∪ Finset.univ.biUnion (fun u => possibleQueryKeys (P u))

private theorem in_all {W : Type} [Fintype W] (f : W → OracleComp RawSHA A) (u : W)
    (rest F : Finset ByteArray)
    (covers : rest ∪ Finset.univ.biUnion (fun i => possibleQueryKeys (f i)) ⊆ F) :
    AllQueriesSatisfy (f u) (· ∈ F) := by
  apply (allQueriesSatisfy_possibleQueryKeys _).mono
  intro x hx
  exact covers (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,hx⟩)))

private theorem footprint {F : Finset ByteArray} {cfg : DeviceConfig}
    (covers : fullKeys C number msg dev P cfg ⊆ F) (u : DigestWords) :
    AllQueriesSatisfy (P u) (· ∈ F) :=
  in_all P u (recoveryKeys C number msg dev P cfg) F covers

/-- Keep the SHAKE prefix history alongside the output. The original is a
single run against a lazy raw SHA cache, with repeated reads preserved. -/
theorem attempt_marginal (s : ∀ u H, Selection C H (dev u)) (score : A → Bool)
    (F : Finset ByteArray) (cfg : DeviceConfig) (covers : fullKeys C number msg dev P cfg ⊆ F) :
    (fun p => (p.1.2, p.2.1.2.1)) <$>
      after (X := fun _ => Response n A) (attempt C number msg dev P s score F) =ᵈ
      (do let u ← $ᵗ DigestWords
          let a ← runPublic (publicBbsReader (P u)) (fun _ => none)
          pure (u,a.1)) := by
  let draws := fun (t : ↥F → BindingDigest) (u : DigestWords) =>
    (do let z ← attempt C number msg dev P s score F (t,u)
        pure (u,z.1.2.1))
  have swap := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (↥F → BindingDigest) : ProbComp _)
    ($ᵗ DigestWords) draws
  unfold after
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [map_bind, bind_assoc, pure_bind,Functor.map_map]
  refine EvalDistEq.trans ?_ (EvalDistEq.trans swap ?_)
  · simp only [draws,bind_pure_comp]
    exact EvalDistEq.refl _
  · apply _root_.EvalDistEq.bind_right
    intro u
    have marg := (joint_original_marginal C number F (P u) msg (dev u)
      (fun t => s u (extend F t)) score (footprint C number msg dev P covers u)).map
        (fun a => (u,a))
    simpa only [draws,attempt,map_bind,map_pure,bind_pure_comp,Functor.map_map] using marg

end
end DeviceBinding.Occupancy
