-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FieldCells

/-! Marginal law of the physical cells for a single field role. Sample
one finite public table before selecting any message or replacement.
The two seeded families are shared across roots, including collisions. -/
namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour.FieldCells
open OracleComp OracleSpec SharedShaXmd
open scoped Classical
noncomputable section
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

/-- Reading an injection of labelled cells out of a uniformly sampled
digest table is uniform on the smaller table. Cells outside the image
are exactly the discarded factor. -/
theorem uniform_restriction {D I X : Type} [Fintype D] [DecidableEq D] [SampleableType X]
    (i : I → D) (inj : Function.Injective i) (pack : (I → BindingDigest) ≃ X) :
    (fun f : D → BindingDigest => pack (f ∘ i)) <$> ($ᵗ (D → BindingDigest)) =ᵈ ($ᵗ X) := by
  let Missing := {d : D // d ∉ Set.range i}
  let restore := fun (z : (I → BindingDigest) × (Missing → BindingDigest)) (d : D) =>
    if h : d ∈ Set.range i then z.1 h.choose else z.2 ⟨d,h⟩
  have at_i (z) (x : I) : restore z (i x) = z.1 x := by
    have mem : i x ∈ Set.range i := ⟨x,rfl⟩
    simp only [restore, mem, dite_true]
    exact congrArg z.1 (inj mem.choose_spec)
  let e : (D → BindingDigest) ≃ (I → BindingDigest) × (Missing → BindingDigest) := {
    toFun := fun f => (f ∘ i, fun d => f d.val)
    invFun := restore
    left_inv := by
      intro f
      funext d
      by_cases h : d ∈ Set.range i
      · obtain ⟨x,rfl⟩ := h
        exact at_i _ _
      · simp only [restore, h, dite_false]
    right_inv := by
      intro z
      apply Prod.ext
      · funext x
        exact at_i _ _
      · funext d
        simp only [restore, d.property, dite_false]
        rfl }
  let _ : Fintype Missing := Fintype.ofFinite Missing
  exact uniform_projection_of_equiv (e.trans (Equiv.prodCongr pack (Equiv.refl _)))

def split : (Slot → BindingDigest) ≃ Triple where
  toFun := fun f => (fun w => f (.inl w), fun s => f (.inr (.inl s)), fun s => f (.inr (.inr s)))
  invFun := fun z => Sum.elim z.1 (Sum.elim z.2.1 z.2.2)
  left_inv := by
    intro f
    funext j
    rcases j with w | (s | s) <;> rfl
  right_inv := by intro z; rfl

def keys (r : FieldRole) : Finset ByteArray := Finset.univ.image (physical r)

theorem mem_keys (r : FieldRole) (i : Slot) : physical r i ∈ keys r :=
  Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

def extend (K : Finset ByteArray) (t : ↥K → BindingDigest) : PublicSHA :=
  fun k => if h : k ∈ K then t ⟨k,h⟩ else 0

/-- All B0 roots and all B1 and B2 seeds for this role occur as
independent coordinates of one uniform physical table. -/
theorem uniform (r : FieldRole) (K : Finset ByteArray) (covers : keys r ⊆ K) :
    (fun t : ↥K → BindingDigest => pull r (extend K t)) <$> ($ᵗ (↥K → BindingDigest)) =ᵈ ($ᵗ Triple) := by
  let i : Slot → ↥K := fun j => ⟨physical r j,covers (mem_keys r j)⟩
  have inj : Function.Injective i := fun _ _ h => physical_injective r (congrArg Subtype.val h)
  have same (t : ↥K → BindingDigest) : pull r (extend K t) = split (t ∘ i) := by
    have get (j : Slot) : extend K t (physical r j) = t (i j) := by
      simp only [extend, covers (mem_keys r j), dite_true, i]
    exact Prod.ext (funext fun w => get (.inl w))
      (Prod.ext (funext fun s => get (.inr (.inl s))) (funext fun s => get (.inr (.inr s))))
  rw [show (fun t => pull r (extend K t)) = split ∘ (fun t => t ∘ i) from funext same]
  exact uniform_restriction i inj split

theorem independent (r : FieldRole) (K : Finset ByteArray) (covers : keys r ⊆ K) :
    (fun t : ↥K → BindingDigest => pull r (extend K t)) <$> ($ᵗ (↥K → BindingDigest)) =ᵈ
      (do let b₀ ← $ᵗ Table
          let b₁ ← $ᵗ Table
          let b₂ ← $ᵗ Table
          pure (b₀,b₁,b₂)) := by
  have law := uniform r K covers
  simp only [Triple, SampleableType.uniformSample_prod_eq_bind Table (Table × Table),
    SampleableType.uniformSample_prod_eq_bind Table Table, bind_assoc, pure_bind] at law
  exact law

/-- All roles can be covered in one finite experiment. This gives
one marginal per role, without requiring cross-role independence. -/
def allKeys : Finset ByteArray :=
  keys .onCurve ∪ keys .link ∪ Finset.univ.biUnion (fun i : SMRound => keys (.pa i))

theorem keys_subset (r : FieldRole) : keys r ⊆ allKeys := by
  intro k hk
  cases r with
  | onCurve => exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl hk)))
  | link => exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr hk)))
  | pa i => exact Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hk⟩))

theorem uniform_event (r : FieldRole) (K : Finset ByteArray) (covers : keys r ⊆ K) (event : Triple → Prop) :
    Pr{let t ← $ᵗ (↥K → BindingDigest)}[event (pull r (extend K t))] =
      Pr{let z ← $ᵗ Triple}[event z] := by
  simpa only [prEvent_map,Function.comp_def] using (uniform r K covers).prEvent_eq event

/-- The selected four-entry words can even depend on the outside
table. The projection forgets them pointwise, before any conditioning. -/
theorem uniform_sha {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (r : FieldRole) (K : Finset ByteArray) (covers : keys r ⊆ K) (choose : (↥K → BindingDigest) → Words n) :
    (fun t => pull r (sha C number (extend K t) (choose t))) <$> ($ᵗ (↥K → BindingDigest)) =ᵈ ($ᵗ Triple) := by
  simp only [pull_sha]
  exact uniform r K covers

/-- Distribution of the *whole function* from replacement root to the
on-curve challenge of the actual retained frame. The random input is
the unconditioned early SHA table. Selection of frame, configuration
and replay words can use this table. -/
theorem onCurve_law {b n : Nat} (C : Cover b) (number : Coordinate b ≃ Fin n)
    (K : Finset ByteArray) (covers : keys .onCurve ⊆ K)
    (choose : (↥K → BindingDigest) → Words n) (cfg : (↥K → BindingDigest) → DeviceConfig)
    (frame : (↥K → BindingDigest) → DeviceFrame) :
    (fun t =>
      let H := sha C number (extend K t) (choose t)
      fun w => fieldChallenge (reply (cfg t) (substitute H (frame t).key w) (frame t).key).onCurve)
        <$> ($ᵗ (↥K → BindingDigest)) =ᵈ
      (fun z w => fieldChallenge (word z w)) <$> ($ᵗ Triple) := by
  have law := (uniform .onCurve K covers).map (fun z w => fieldChallenge (word z w))
  rw [Functor.map_map] at law
  simp only [onCurve, pull_sha]
  exact law

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour.FieldCells
