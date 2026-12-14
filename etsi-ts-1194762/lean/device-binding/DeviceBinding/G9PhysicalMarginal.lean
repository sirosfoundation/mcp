-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9ScalarCollisionTrials

/-! # Original SHA marginal of the fixed-cover physical search

The outside table and replay coordinates are sampled independently. Each
byte address reads its unique coordinate, if any, or its own outside cell.
This gives a uniform marginal on the entire finite query footprint, even
when that footprint overlaps the replay addresses.
-/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour
open OracleComp OracleSpec SharedShaXmd AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open DeviceBinding.PublicRounds Star FieldCells
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

variable {b n : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin n) (F : Finset ByteArray)

private def sourceCell (k : ↥F) : ↥F ⊕ Fin n :=
  match locate C number k.val with
  | none => .inl k
  | some j => .inr j

private theorem sourceCell_injective : Function.Injective (sourceCell C number F) := by
  intro k l same
  unfold sourceCell at same
  cases h : locate C number k.val <;> cases g : locate C number l.val <;>
    simp only [h, g, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at same
  · exact same
  · exact Subtype.ext (((located C number _ _).mp h).trans
      ((congrArg (address C number) same).trans ((located C number _ _).mp g).symm))

private def merge (n : ℕ) :
    ((↥F → BindingDigest) × Words n) ≃ ((↥F ⊕ Fin n) → BindingDigest) where
  toFun pair := Sum.elim pair.1 pair.2
  invFun x := (x ∘ Sum.inl, x ∘ Sum.inr)
  left_inv _ := rfl
  right_inv x := by funext k; cases k <;> rfl

/-- Uniform outside and replay words induce exactly uniform SHA values on
the selected finite set. No disjointness between the two sets is required. -/
theorem physical_restriction_uniform :
    (fun z : (↥F → BindingDigest) × Words n => fun k : ↥F =>
      sha C number (extend F z.1) z.2 k.val) <$>
        ($ᵗ ((↥F → BindingDigest) × Words n)) =ᵈ ($ᵗ (↥F → BindingDigest)) := by
  let i := sourceCell C number F
  have split := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (merge F n).bijective).map (fun f => f ∘ i)
  rw [Functor.map_map] at split
  have same : (fun z => merge F n z ∘ i) =
      fun z : (↥F → BindingDigest) × Words n => fun k : ↥F =>
        sha C number (extend F z.1) z.2 k.val := by
    funext z k
    simp only [Function.comp_apply, i, sourceCell, sha]
    cases locate C number k.val with
    | none => simp [extend]; rfl
    | some j => rfl
  rw [same] at split
  exact split.trans (uniform_restriction i (sourceCell_injective C number F) (Equiv.refl _))

variable {A : Type} (P : OracleComp RawSHA A)

/-- A covered adaptive raw client has the same output law as a lazy SHA
run with empty cache, before any restriction to successful executions. -/
theorem physical_raw_marginal (covers : AllQueriesSatisfy P (· ∈ F)) :
    (fun z : (↥F → BindingDigest) × Words n => run P (sha C number (extend F z.1) z.2))
      <$> ($ᵗ ((↥F → BindingDigest) × Words n)) =ᵈ
      Prod.fst <$> runPublic (publicBbsReader P) (fun _ => none) := by
  have observe (H : PublicSHA) :
      run P (extend F (fun k : ↥F => H k.val)) = run P H := by
    let obs := fun t : ↥F → BindingDigest => evalWithAnswerFn (QueryImpl.ofFn t) (restrictQueries F P covers)
    have read (G : PublicSHA) : obs (fun k => G k.val) = run P G := evalWithAnswerFn_restrictQueries F P covers G
    rw [← read, ← read]
    congr 1
    funext k
    simp [extend]
  have law := (physical_restriction_uniform C number F).map
    (fun t => run P (extend F t))
  rw [Functor.map_map] at law
  have eq : (fun z : (↥F → BindingDigest) × Words n =>
      run P (extend F fun k : ↥F => sha C number (extend F z.1) z.2 k.val)) =
      fun z => run P (sha C number (extend F z.1) z.2) := by
    funext z
    exact observe _
  rw [eq] at law
  exact law.trans (finiteRawLaw P F covers)

variable (msg : A → Fin 3 → ByteArray) (dev : A → DeviceFrame)
  (s : ∀ t : ↥F → BindingDigest, Selection C (extend F t) dev) (score : A → Bool)

/-- Projecting the retained original output of the physical search preserves
the lazy SHA client law. The selections may depend on the outside table.
The cover, numbering and raw client are fixed before that draw. -/
theorem joint_original_marginal (covers : AllQueriesSatisfy P (· ∈ F)) :
    (do
      let t ← $ᵗ (↥F → BindingDigest)
      let z ← joint C number (extend F t) msg dev (s t) P score
      pure z.1.2.1) =ᵈ
      Prod.fst <$> runPublic (publicBbsReader P) (fun _ => none) := by
  refine EvalDistEq.trans ?_ (physical_raw_marginal C number F P covers)
  rw [SampleableType.uniformSample_prod_eq_bind, map_bind]
  apply _root_.EvalDistEq.bind_right
  intro t
  have marginal := (search_marginal (simulateQ (route C number (extend F t)) P) score
    (pick C number (extend F t) msg dev (s t))).map Prod.snd
  simp only [Functor.map_map, exactRun] at marginal
  simpa only [joint, bind_pure_comp, map_bind, map_pure, Functor.map_map] using marginal

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
