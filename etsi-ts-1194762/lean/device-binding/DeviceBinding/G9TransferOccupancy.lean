-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9DeviceHeavy
import DeviceBinding.G9FieldTable
import DeviceBinding.G9OccupancyUnions

/-! # Simultaneous transfer occupancy in one finite SHA table

For a fixed limb, the direct SHA words at all roots and repetitions form
a uniform subtable. Counting only 128 bits of the joint prefix tuple
suffices even when the verifier compares a longer vector. -/

namespace DeviceBinding.SharedShaReplay.FourEntry.PublicFour

open Occupancy SharedShaXmd ShakeFork ShakeFork.Counting FieldCells
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

private theorem small_reindex {D Y : Type} [Fintype D] [Fintype Y]
    (e : D ≃ Y) {k r : ℕ} {E : Y → Prop} (h : Occupancy.Small k r E) :
    Occupancy.Small k r (fun x => E (e x)) := by
  unfold Occupancy.Small at *
  have eq : (Finset.univ.filter fun x => E (e x)).card = (Finset.univ.filter E).card :=
    Finset.card_equiv e (by intro x; simp)
  rwa [eq, Fintype.card_congr e]

/-- Pull a count back to a larger physical table, discarding the
uninspected coordinates. The count is unchanged as a fraction. -/
private theorem small_restriction {D I Y : Type} [Fintype D] [DecidableEq D] [Fintype Y]
    (i : I → D) (inj : Function.Injective i) (pack : (I → BindingDigest) ≃ Y)
    {k r : ℕ} {E : Y → Prop} (h : Occupancy.Small k r E) :
    Occupancy.Small k r (fun t : D → BindingDigest => E (pack (t ∘ i))) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range i) (fun _ => BindingDigest)).trans
    (Equiv.prodCongr (((Equiv.ofInjective i inj).symm.arrowCongr (Equiv.refl BindingDigest)).trans pack)
      (Equiv.refl _))
  exact small_reindex e h.lift_right

private abbrev PrefixTuple (bits reps : ℕ) := Fin reps → Fin (2 ^ bits)
private abbrev Extra (bits reps : ℕ) := Fin (2 ^ (bits * reps - 128))

/-- Each coarse class contains exactly as many tuples as the other
classes. No specific ordering of the tuples is needed. -/
private def classes {bits reps : ℕ} (entropy : 128 ≤ bits * reps) :
    PrefixTuple bits reps ≃ Prefix128 × Extra bits reps :=
  Fintype.equivOfCardEq (by
    simp only [PrefixTuple, Prefix128, Extra, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_fin, ← pow_mul, ← pow_add, Nat.add_sub_of_le entropy])

private theorem tuple_card {bits reps : ℕ} (fits : bits ≤ 256)
    (y : PrefixTuple bits reps) :
    (Finset.univ.filter fun w : TransferBlock reps => limbChallenge bits fits w = y).card ≤
      (2 ^ (256 - bits)) ^ reps := by
  by_cases h : ∃ w, limbChallenge bits fits w = y
  · obtain ⟨w,rfl⟩ := h
    exact limbChallenge_fiber fits w
  · push Not at h
    simp [h]

private def classBlocks {bits reps : ℕ} (fits : bits ≤ 256) (entropy : 128 ≤ bits * reps)
    (y : Prefix128) : Finset (TransferBlock reps) :=
  Finset.univ.filter fun w => (classes entropy (limbChallenge bits fits w)).1 = y

private theorem class_card {bits reps : ℕ} (fits : bits ≤ 256) (entropy : 128 ≤ bits * reps)
    (y : Prefix128) :
    (classBlocks fits entropy y).card ≤ 2 ^ (bits * reps - 128) * (2 ^ (256 - bits)) ^ reps := by
  let fibre := fun z : Extra bits reps => Finset.univ.filter fun w : TransferBlock reps =>
    limbChallenge bits fits w = (classes entropy).symm (y,z)
  have covers : classBlocks fits entropy y ⊆ Finset.univ.biUnion fibre := by
    intro w hw
    refine Finset.mem_biUnion.mpr ⟨(classes entropy (limbChallenge bits fits w)).2,
      Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact (classes entropy).eq_symm_apply.mpr (Prod.ext (Finset.mem_filter.mp hw).2 rfl)
  refine ((Finset.card_le_card covers).trans Finset.card_biUnion_le).trans ?_
  have step (z : Extra bits reps) : (fibre z).card ≤ (2 ^ (256 - bits)) ^ reps :=
    tuple_card fits _
  exact (Finset.sum_le_sum (s := Finset.univ) (fun z _ => step z)).trans_eq (by simp [Extra])

private theorem class_mass {bits reps : ℕ} (fits : bits ≤ 256) (entropy : 128 ≤ bits * reps)
    (y : Prefix128) :
    (∑ _d : BindingDigest, (classBlocks fits entropy y).card) ≤
      2 ^ 128 * Fintype.card (TransferBlock reps) := by
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
  refine (Nat.mul_le_mul_left _ (class_card fits entropy y)).trans_eq ?_
  simp only [BindingDigest, TransferBlock, Fintype.card_fun, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  rw [Nat.sub_mul]
  have bound := Nat.mul_le_mul_right reps fits
  congr 1
  omega

/-- A large fibre for a full prefix tuple entails at least as many
hits in the tuple's coarse class. -/
private theorem rows_rare {bits reps : ℕ} (fits : bits ≤ 256) (entropy : 128 ≤ bits * reps)
    (k : ℕ) :
    Occupancy.Small k (2 ^ 128) (fun f : BindingDigest → TransferBlock reps =>
      ¬ DeviceFibres (fun d => limbChallenge bits fits (f d)) (2 * 2 ^ 128 + k)) := by
  have rare := simultaneously (fun y (_ : BindingDigest) => classBlocks fits entropy y)
    k (2 ^ 128) (Nat.two_pow_pos _) (class_mass fits entropy)
  rw [show Fintype.card Prefix128 = 2 ^ 128 from Fintype.card_fin _] at rare
  refine rare.mono ?_
  intro f bad
  unfold DeviceFibres at bad
  obtain ⟨z,hz⟩ := not_forall.mp bad
  refine ⟨(classes entropy z).1, (le_of_not_ge hz).trans (Finset.card_le_card ?_)⟩
  intro d hd
  let _ : DecidableEq (TransferBlock reps) := Classical.typeDecidableEq _
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  exact congrArg (fun v => (classes entropy v).1) (Finset.mem_filter.mp hd).2

/-- All direct transfer addresses over all possible replacement roots. -/
def transferKeys (cfg : DeviceConfig) : Finset ByteArray :=
  Finset.univ.image (fun p : Fin cfg.limbs × Fin cfg.reps × BindingDigest =>
    transferAddress p.2.2 p.1 p.2.1)

theorem mem_transferKeys (cfg : DeviceConfig) (d : BindingDigest) (j : Fin cfg.limbs)
    (i : Fin cfg.reps) : transferAddress d j i ∈ transferKeys cfg := by
  exact Finset.mem_image.mpr ⟨(j,i,d),Finset.mem_univ _,rfl⟩

/-- On one unconditioned uniform finite SHA table, bound the chance
that some limb has a large fibre, simultaneously over all possible
challenge centres. The union over limbs needs no independence. -/
theorem transfer_rare (cfg : DeviceConfig) (fits : cfg.bits ≤ 256)
    (size : cfg.limbs * cfg.reps ≤ 65536) (entropy : 128 ≤ cfg.bits * cfg.reps)
    (K : Finset ByteArray) (covers : transferKeys cfg ⊆ K) (k : ℕ) :
    Occupancy.Small k (cfg.limbs * 2 ^ 128) (fun t : ↥K → BindingDigest =>
      ∃ j, ¬ DeviceFibres (transferPrefixes cfg fits (extend K t) j) (2 * 2 ^ 128 + k)) := by
  let bad := fun (j : Fin cfg.limbs) (t : ↥K → BindingDigest) =>
    ¬ DeviceFibres (transferPrefixes cfg fits (extend K t) j) (2 * 2 ^ 128 + k)
  suffices each : ∀ j, Occupancy.Small k (2 ^ 128) (bad j) by
    simpa only [Fintype.card_fin] using small_union bad each
  intro j
  have mem (d : BindingDigest) (r : Fin cfg.reps) : transferAddress d j r ∈ K := by
    apply covers
    exact mem_transferKeys cfg d j r
  let i : BindingDigest × Fin cfg.reps → ↥K := fun p =>
    ⟨transferAddress p.1 j p.2, mem p.1 p.2⟩
  have inj : Function.Injective i := fun _ _ h => transferFamily_injective size j (congrArg Subtype.val h)
  have rare := small_restriction i inj (Equiv.curry _ _ _) (rows_rare fits entropy k)
  refine rare.mono ?_
  intro t ht
  have same : transferPrefixes cfg fits (extend K t) j =
      fun d => limbChallenge cfg.bits fits (fun r => t (i (d,r))) := by
    funext d
    simp only [transferPrefixes, extend, mem, dite_true, i]
  unfold bad at ht
  rw [same] at ht
  exact ht

end
end DeviceBinding.SharedShaReplay.FourEntry.PublicFour
