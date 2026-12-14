-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9OccupancyUnions
import DeviceBinding.G9FieldCells

open OracleComp OracleSpec ENNReal
open scoped Classical
namespace DeviceBinding.Occupancy

set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
set_option exponentiation.threshold 1024
noncomputable section

open SharedShaXmd SharedShaReplay SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.FourEntry.PublicFour.FieldCells
abbrev Target := Fin coordinatePrime

/-- Drop the B2 condition. Membership only says that some continuation
of the first word could give the target residue. -/
def eligible (y : Target) : Finset BindingDigest :=
  Finset.univ.filter fun v => ∃ u, fieldChallenge (toFieldWord (output v u)) = y.val

theorem eligible_le (y : Target) : (eligible y).card ≤ fieldFiberBound := by
  let test := fun v u => fieldChallenge (toFieldWord (output v u)) = y.val
  let next := fun v => if h : ∃ u, test v u then h.choose else (0 : BindingDigest)
  refine le_trans (Finset.card_le_card ?_) (first_field_fiber next y.val)
  intro v hv
  have found : ∃ u, test v u := (Finset.mem_filter.mp hv).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  change test v (next v)
  unfold next
  split
  · exact found.choose_spec
  · rename_i bad
    exact (bad found).elim

def firstLimit (k : ℕ) := 2 * fieldFiberBound + k
def fieldLimit (k : ℕ) := 2 * firstLimit k + k

def inside {D W : Type} [Fintype D] (s : D → Finset W) (f : D → W) :=
  Finset.univ.filter fun i => f i ∈ s i

def seeds (t : Table) (y : Target) : Finset BindingDigest :=
  inside (fun _ => eligible y) t

def firstCrowded (k : ℕ) (t : Table) : Prop := ∃ y, firstLimit k ≤ (seeds t y).card

theorem first_rare (k : ℕ) : Small k coordinatePrime (firstCrowded k) := by
  have a := simultaneously (D := BindingDigest) (fun y _ => eligible y) k fieldFiberBound
    (by unfold fieldFiberBound; exact Nat.succ_pos _) (by
      intro y
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (eligible_le y))
  rw [show Fintype.card Target = coordinatePrime from Fintype.card_fin _] at a
  exact a

/-- Count roots mapping into any one of the eligible B1 sets. A repeated
B0 reply still counts once for each root that gave it. -/
def seedCrowded (k : ℕ) (t : Table) (b0s : Table) : Prop :=
  ¬ firstCrowded k t ∧ ∃ y, fieldLimit k ≤ hits (fun _ => seeds t y) b0s

theorem seed_rare (k : ℕ) (t : Table) : Small k coordinatePrime (seedCrowded k t) := by
  by_cases h : firstCrowded k t
  · have eq : seedCrowded k t = fun _ => False := by funext f; simp [seedCrowded,h]
    rw [eq]
    apply (small_iff (fun _ : Table => False)).mpr
    rw [Finset.filter_false_of_mem (by simp),Finset.card_empty,Nat.mul_zero]
    exact Nat.zero_le _
  have pos : 0 < firstLimit k := by
    have e : 0 < fieldFiberBound := by unfold fieldFiberBound; exact Nat.succ_pos _
    unfold firstLimit
    omega
  have a := simultaneously (D := BindingDigest) (fun y _ => seeds t y) k (firstLimit k)
    pos (by
      intro y
      rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_of_not_ge (fun bad => h ⟨y,bad⟩))))
  rw [show Fintype.card Target = coordinatePrime from Fintype.card_fin _] at a
  exact a.mono (fun _ h => h.2)

def fieldCrowded (k : ℕ) (t : Triple) : Prop :=
  ∃ y : Target, fieldLimit k ≤
    (Finset.univ.filter fun w => fieldChallenge (word t w) = y.val).card

private theorem subset_hits {D W : Type} [Fintype D]
    (p : D → Prop) [DecidablePred p] (sets : D → Finset W) (f : D → W)
    (h : ∀ i, p i → f i ∈ sets i) :
    (Finset.univ.filter p).card ≤ hits sets f := by
  unfold hits
  refine Finset.card_le_card ?_
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h i (Finset.mem_filter.mp hi).2⟩

private theorem mem_inside {D W : Type} [Fintype D] (s : D → Finset W) (f : D → W) (i : D)
    (hi : f i ∈ s i) : i ∈ inside s f :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

theorem field_rare (k : ℕ) : Small k (coordinatePrime + coordinatePrime) (fieldCrowded k) := by
  have h₁ : Small k coordinatePrime (fun t : Triple => firstCrowded k t.2.1) :=
    (first_rare k).lift_right.lift_left
  have h₀ : Small k coordinatePrime (fun t : Triple => seedCrowded k t.2.1 t.1) :=
    small_left (fun f (q : Table × Table) => seedCrowded k q.1 f) (fun q => seed_rare k q.1)
  apply (h₁.or h₀).mono
  rintro t ⟨y,hy⟩
  by_cases h : firstCrowded k t.2.1
  · exact .inl h
  refine .inr ⟨h,y,hy.trans (subset_hits _ (fun _ => seeds t.2.1 y) t.1 ?_)⟩
  intro w hw'
  refine mem_inside (fun _ => eligible y) t.2.1 (t.1 w) ?_
  unfold eligible
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  exact ⟨t.2.2 (xorWord (t.1 w) (t.2.1 (t.1 w))), hw'⟩

end
end DeviceBinding.Occupancy
