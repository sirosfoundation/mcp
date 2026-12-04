-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsSeeds
import DeviceBinding.AuxiliaryPublicRouter

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd AuxiliaryXmd

/-- A uniformly sampled function restricted along an injection is still uniform. -/
private theorem uniform_at {D K : Type} [Fintype D] [Fintype K] [DecidableEq D]
    (i : K → D) (inj : Function.Injective i) :
    (fun f : D → BindingDigest => f ∘ i) <$> ($ᵗ (D → BindingDigest)) =ᵈ ($ᵗ (K → BindingDigest)) := by
  classical
  let Missing := {d : D // d ∉ Set.range i}
  let assemble := fun (z : (K → BindingDigest) × (Missing → BindingDigest)) (d : D) =>
    if h : d ∈ Set.range i then z.1 h.choose else z.2 ⟨d,h⟩
  have at_i (z) (k : K) : assemble z (i k) = z.1 k := by
    have mem : i k ∈ Set.range i := ⟨k,rfl⟩
    simp only [assemble, mem, dite_true]
    exact congrArg z.1 (inj mem.choose_spec)
  let e : (D → BindingDigest) ≃ (K → BindingDigest) × (Missing → BindingDigest) := {
    toFun := fun f => (f ∘ i, fun d => f d.val)
    invFun := assemble
    left_inv := by
      intro f
      funext d
      by_cases h : d ∈ Set.range i
      · obtain ⟨k,rfl⟩ := h
        exact at_i _ _
      · simp only [assemble, h, dite_false]
    right_inv := by
      intro z
      apply Prod.ext
      · funext k
        exact at_i _ _
      · funext d
        simp only [assemble, d.property, dite_false]
        rfl }
  let _ : Fintype Missing := Fintype.ofFinite Missing
  exact uniform_projection_of_equiv e

private abbrev Source (limbs reps : Nat) (keys : Finset ByteArray) :=
  BindingDigest ⊕ (RawRole limbs reps ⊕ ↥keys)

private def source {limbs reps : Nat} {keys : Finset ByteArray} (k : ↥keys) : Source limbs reps keys :=
  match readFirst bbsTag k.val with
  | some d => .inl d
  | none => match readRole limbs reps k.val with
    | some r => .inr (.inl r)
    | none => .inr (.inr k)

private def byteSource {limbs reps : Nat} {keys : Finset ByteArray} : Source limbs reps keys → ByteArray
  | .inl d => blockKey d.val 1 bbsTag
  | .inr (.inl r) => byteOf r
  | .inr (.inr k) => k.val

private theorem source_inj {limbs reps : Nat} (fits : limbs*reps ≤ 65536) (keys : Finset ByteArray) :
    Function.Injective (source (limbs := limbs) (reps := reps) (keys := keys)) := by
  have back (k : ↥keys) : byteSource (source (limbs := limbs) (reps := reps) k) = k.val := by
    unfold source
    split
    · rename_i d hd
      exact ((readFirst_spec _ _ _).mp hd).symm
    · split
      · rename_i r hr
        exact (role_sound fits _ _ hr).symm
      · rfl
  intro k j eq
  exact Subtype.ext ((back k).symm.trans ((congrArg byteSource eq).trans (back j)))

private def sourceTable (limbs reps : Nat) (keys : Finset ByteArray) :
    ((World limbs reps × SeedTable) × (↥keys → BindingDigest)) ≃ (Source limbs reps keys → BindingDigest) where
  toFun := fun z => Sum.elim z.1.2 (Sum.elim (cell z.1.1) z.2)
  invFun := fun f => (((coordinates limbs reps).symm (fun r => f (.inr (.inl r))), fun d => f (.inl d)),
    fun k => f (.inr (.inr k)))
  left_inv := by intro z; exact Prod.ext (Prod.ext ((coordinates limbs reps).symm_apply_apply _) rfl) rfl
  right_inv := by
    intro f
    funext d
    rcases d with d | (r | k)
    · rfl
    · exact congrFun ((coordinates limbs reps).apply_symm_apply (fun r => f (.inr (.inl r)))) r
    · rfl

/-- Sample the registered world, BBS seed table, and the remaining reachable public SHA
bytes independently. The assembled answers on any finite set of byte addresses are *exactly*
a uniform SHA table on that set. Previously visited addresses retain the same answer. -/
theorem bbsPublicTable_uniform {limbs reps : Nat} (fits : limbs*reps ≤ 65536) (keys : Finset ByteArray) :
    (fun z : ((World limbs reps × SeedTable) × (↥keys → BindingDigest)) =>
      fun k : ↥keys => sha (bbsOutside (fun x => if h : x ∈ keys then z.2 ⟨x,h⟩ else 0) z.1.2) z.1.1 k.val)
      <$> ($ᵗ ((World limbs reps × SeedTable) × (↥keys → BindingDigest))) =ᵈ ($ᵗ (↥keys → BindingDigest)) := by
  classical
  let e := sourceTable limbs reps keys
  have uniform := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map
    (fun f : Source limbs reps keys → BindingDigest => f ∘ source)
  rw [Functor.map_map] at uniform
  refine EvalDistEq.trans ?_ (uniform.trans (uniform_at _ (source_inj fits keys)))
  have eq : (fun z : ((World limbs reps × SeedTable) × (↥keys → BindingDigest)) =>
      fun k : ↥keys => sha (bbsOutside (fun x => if h : x ∈ keys then z.2 ⟨x,h⟩ else 0) z.1.2) z.1.1 k.val) =
      (fun f : Source limbs reps keys → BindingDigest => f ∘ source) ∘ e := by
    funext z k
    rw [sha_bbsOutside fits]
    cases hb : readFirst bbsTag k.val with
    | some d => simp [joinFirst,hb,source,e,sourceTable,Function.comp_def]
    | none =>
      simp only [joinFirst,hb]
      rw [dispatch fits]
      cases hr : readRole limbs reps k.val <;> simp [e,sourceTable,source,hb,hr,Function.comp_def,k.property]
  rw [eq]
  rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
