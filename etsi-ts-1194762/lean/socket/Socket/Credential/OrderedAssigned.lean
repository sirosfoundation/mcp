-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedTaggedSession

/-! # Charging the old table once across an ordered list of tags

A valid global cache cover can be split among the role domains. Even with
many providers, the sum of the cardinalities of the resulting covers is
bounded by the size of the original cover. This uses separation only
within each presentation, with no global freshness assumption.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

variable {D E : ι → Type} (tags : ∀ i, OracleImage.Partition (D i) (E i) H)

private theorem inject (i : ι) : Function.Injective (tags i).left := by
  intro x y he
  simpa [(tags i).l] using congrArg (tags i).read he

noncomputable def assigned (c : Finset H) (i : ι) : Finset (D i) :=
  c.preimage (tags i).left (inject tags i).injOn

theorem assigned_iff (c : Finset H) (i : ι) (x : D i) :
    x ∈ assigned tags c i ↔ (tags i).left x ∈ c :=
  Finset.mem_preimage

theorem assigned_total (c : Finset H) (order : List ι) (sep : Separated tags order) :
    (order.map (fun i => (assigned tags c i).card)).sum ≤ c.card := by
  classical
  have invariant : ∃ used : Finset H, used ⊆ c ∧
      used.card = (order.map (fun i => (assigned tags c i).card)).sum ∧
      ∀ a ∈ used, ∃ i ∈ order, ∃ x, (tags i).left x = a := by
    induction order using List.reverseRecOn with
    | nil => exact ⟨∅,by simp,by simp,by simp⟩
    | append_singleton past i ih =>
      have s : Separated tags past := fun b j next => sep b j (next.extend i)
      obtain ⟨used,sub,eq,src⟩ := ih s
      let fresh := (assigned tags c i).image (tags i).left
      have disj : Disjoint used fresh := by
        apply Finset.disjoint_left.mpr
        intro a ha h
        obtain ⟨j,hj,x,hx⟩ := src a ha
        obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h
        exact sep past i ⟨[],rfl⟩ j hj x y (hx.trans hy.symm)
      refine ⟨used ∪ fresh,?_,?_,?_⟩
      · intro a ha
        rcases Finset.mem_union.mp ha with h | h
        · exact sub h
        obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
        exact (assigned_iff tags c i y).mp hy
      · rw [Finset.card_union_of_disjoint disj,eq,List.map_append,List.sum_append]
        simp [fresh,Finset.card_image_of_injective _ (inject tags i)]
      intro a ha
      rcases Finset.mem_union.mp ha with h | h
      · obtain ⟨j,hj,hx⟩ := src a h
        exact ⟨j,List.mem_append_left _ hj,hx⟩
      obtain ⟨y,_,hy⟩ := Finset.mem_image.mp h
      exact ⟨i,by simp,y,hy⟩
  obtain ⟨used,sub,eq,_⟩ := invariant
  rw [← eq]
  exact Finset.card_le_card sub

theorem assigned_cost (c : Finset H) (order : List ι) (sep : Separated tags order)
    (δ : ι → ℝ≥0∞) (rate : ℝ≥0∞) :
    (order.map (fun i => δ i + (assigned tags c i).card * rate)).sum ≤
      (order.map δ).sum + c.card * rate := by
  have eq : (order.map (fun i => δ i + (assigned tags c i).card * rate)).sum =
      (order.map δ).sum + ((order.map (fun i => (assigned tags c i).card)).sum : ℕ) * rate := by
    clear sep
    induction order with
    | nil => simp
    | cons i past ih =>
      simp only [List.map_cons,List.sum_cons,ih,Nat.cast_add,add_mul]
      ac_rfl
  rw [eq]
  have h := assigned_total tags c order sep
  gcongr

end Socket.Credential.Ordered.Repeated
