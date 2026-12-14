-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9Occupancy

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

variable {D W Y : Type} [Fintype D] [Fintype W] [Fintype Y]

/-- At most r / 2^k of all assignments. No hypothesis about the
distribution of any variable chosen *after* observing the table. -/
def Small (k r : ℕ) (E : D → Prop) : Prop :=
  2 ^ k * (Finset.univ.filter E).card ≤ r * Fintype.card D

variable {k r s : ℕ} {E F : D → Prop}

theorem small_iff (p : D → Prop) [dp : DecidablePred p] : Small k r p ↔
    2^k * (Finset.univ.filter p).card ≤ r * Fintype.card D := by
  unfold Small
  have same : dp = (fun x => Classical.propDecidable (p x)) := Subsingleton.elim _ _
  subst dp
  rfl

theorem Small.mono (h : Small k r E) (sub : ∀ x, F x → E x) : Small k r F := by
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
  exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, sub x (Finset.mem_filter.mp hx).2⟩

theorem Small.or (h : Small k r E) (g : Small k s F) :
    Small k (r+s) (fun x => E x ∨ F x) := by
  unfold Small at h g
  apply (small_iff (fun x => E x ∨ F x)).mpr
  have sub : (Finset.univ.filter fun x => E x ∨ F x) ⊆
      (Finset.univ.filter E ∪ Finset.univ.filter F) := by
    intro x hx
    simpa using hx
  rw [Nat.add_mul]
  refine (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans
    (Finset.card_union_le _ _))).trans ?_
  rw [Nat.mul_add]
  exact Nat.add_le_add h g

theorem small_union (p : Y → D → Prop) (h : ∀ y, Small k r (p y)) :
    Small k (Fintype.card Y * r) (fun x => ∃ y, p y x) := by
  unfold Small at h
  apply (small_iff (fun x => ∃ y, p y x)).mpr
  have sub : (Finset.univ.filter fun x => ∃ y, p y x) ⊆
      Finset.univ.biUnion (fun y => Finset.univ.filter (p y)) := by
    intro x hx
    simpa using hx
  refine (Nat.mul_le_mul_left _ ((Finset.card_le_card sub).trans
    (Finset.card_biUnion_le))).trans ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun y _ => h y)).trans (by simp [Nat.mul_assoc])

private theorem sum_count (p : D → W → Prop) :
    (Finset.univ.filter fun z : D × W => p z.1 z.2).card =
      ∑ x, (Finset.univ.filter (p x)).card := by
  have eq := Fintype.sum_prod_type (fun z : D × W => if p z.1 z.2 then 1 else (0 : ℕ))
  simpa only [Finset.sum_boole, Nat.cast_id] using eq

theorem small_right (p : D → W → Prop) (h : ∀ d, Small k r (p d)) :
    Small k r (fun z : D × W => p z.1 z.2) := by
  unfold Small at *
  rw [sum_count,Finset.mul_sum,Fintype.card_prod]
  exact (Finset.sum_le_sum (fun d _ => h d)).trans (by simp; exact le_of_eq (by ac_rfl))

theorem small_left (p : D → W → Prop) (h : ∀ w, Small k r (fun d => p d w)) :
    Small k r (fun z : D × W => p z.1 z.2) := by
  unfold Small at *
  have eq : (Finset.univ.filter fun z : D × W => p z.1 z.2).card =
      (Finset.univ.filter fun z : W × D => p z.2 z.1).card := by
    rw [sum_count, sum_count (fun w d => p d w)]
    have flip := Finset.sum_comm (s := (Finset.univ : Finset D)) (t := (Finset.univ : Finset W))
      (f := fun d w => if p d w then 1 else (0 : ℕ))
    simpa only [Finset.sum_boole,Nat.cast_id] using flip
  rw [eq, sum_count (fun w d => p d w),Finset.mul_sum,Fintype.card_prod]
  exact (Finset.sum_le_sum (fun w _ => h w)).trans (by simp; exact le_of_eq (by ac_rfl))

theorem Small.lift_right (h : Small k r E) :
    Small k r (fun z : D × W => E z.1) :=
  small_left (fun x _ => E x) (fun _ => h)

theorem Small.lift_left (h : Small k r E) :
    Small k r (fun z : W × D => E z.2) :=
  small_right (fun _ x => E x) (fun _ => h)

theorem simultaneously [DecidableEq D] [Nonempty W]
    (good : Y → D → Finset W) (k U : ℕ) (pos : 0 < U)
    (mass : ∀ y, (∑ i, (good y i).card) ≤ U * Fintype.card W) :
    Small k (Fintype.card Y) (fun f : D → W => ∃ y, 2 * U + k ≤ hits (good y) f) := by
  rw [← Nat.mul_one (Fintype.card Y)]
  refine small_union (fun y f => 2 * U + k ≤ hits (good y) f) (r := 1) ?_
  intro y
  apply (small_iff (fun f => 2 * U + k ≤ hits (good y) f)).mpr
  rw [Nat.one_mul]
  exact rare (good y) k U pos (mass y)

end
end DeviceBinding.Occupancy
