-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkCounting

/-! Bound the mass of accepting originals with too few usable auxiliary
partners. Each role may use its own partner on the same original. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork.Counting
open OracleComp OracleSpec

variable {Key Word : Type} [Fintype Key] [Fintype Word] [DecidableEq Key] [DecidableEq Word]

/-- Alternatives which still accept at the selected address and meet a
role's compatibility check. The check may depend on the whole original. -/
noncomputable def usable (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (compatible : Table Key Word → Word → Prop) (c : Table Key Word) : Finset Word := by
  classical
  exact (alternatives acc pick c).filter (compatible c)

theorem mem_usable (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (compatible : Table Key Word → Word → Prop) (c : Table Key Word) (w : Word) :
    w ∈ usable acc pick compatible c ↔ w ∈ alternatives acc pick c ∧ compatible c w := by
  classical
  exact Finset.mem_filter

/-- Among uniform originals, the mass that accept but have at most h usable
partners is at most q*(ell+h)/|Word|. The ell budget includes the original
word. No uniformity of the accepting partners or of compatibility is assumed. -/
theorem rare_auxiliary_centers {A : Type} (P : OracleComp (Key →ₒ Word) A) (q : Nat)
    (budget : IsQueryBoundP P (fun _ => True) q) (zero : Word)
    (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (selected : ∀ c ∈ acc, pick c ∈ visitSet P c)
    (compatible : Table Key Word → Word → Prop) (ell h : Nat)
    (incompatible : ∀ c ∈ acc, ((alternatives acc pick c) \ usable acc pick compatible c).card + 1 ≤ ell) :
    let rare := acc.filter fun c => (usable acc pick compatible c).card ≤ h
    Fintype.card Word * rare.card ≤ Fintype.card (Table Key Word) * q * (ell+h) := by
  classical
  let rare := acc.filter fun c => (usable acc pick compatible c).card ≤ h
  change Fintype.card Word * rare.card ≤ _
  have sub : rare ⊆ acc := Finset.filter_subset _ _
  have one (c) (hc : c ∈ rare) : (alternatives rare pick c).card + 1 ≤ ell+h := by
    have mono : alternatives rare pick c ⊆ alternatives acc pick c := by
      intro w hw
      obtain ⟨hw', ha, hk⟩ := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw', sub ha, hk⟩
    have parts := Finset.card_sdiff_add_card_eq_card
      (show usable acc pick compatible c ⊆ alternatives acc pick c from Finset.filter_subset _ _)
    have small := (Finset.mem_filter.mp hc).2
    have bad := incompatible c (sub hc)
    have alt := Finset.card_le_card mono
    omega
  have total : (∑ c ∈ rare, (alternatives rare pick c).card) + rare.card ≤ rare.card * (ell+h) := by
    simpa [Finset.sum_add_distrib] using (Finset.sum_le_sum one)
  have count := oneWord_program P q budget zero rare pick (fun c hc => selected c (sub hc))
  by_cases empty : rare.card = 0
  · simp [empty]
  · have mul : (Fintype.card Word * rare.card) * rare.card ≤
        (Fintype.card (Table Key Word) * q * (ell+h)) * rare.card := by
      calc
        _ = Fintype.card Word * rare.card ^ 2 := by ring
        _ ≤ _ := count
        _ ≤ Fintype.card (Table Key Word) * q * (rare.card * (ell+h)) := Nat.mul_le_mul_left _ total
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right mul (Nat.pos_of_ne_zero empty)

/-- Hash outputs may be truncated or reduced before a verifier uses them.
For a fixed original, only the size of the fiber of its actual projected
challenge is needed. Setting h to zero bounds originals with no witness. -/
theorem projected_auxiliary_centers {A Value : Type} [DecidableEq Value]
    (P : OracleComp (Key →ₒ Word) A) (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q)
    (zero : Word) (acc : Finset (Table Key Word)) (pick : Table Key Word → Key)
    (selected : ∀ c ∈ acc, pick c ∈ visitSet P c)
    (project : Table Key Word → Word → Value) (ell h : Nat)
    (fiber : ∀ c ∈ acc, (Finset.univ.filter fun w => project c w = project c (c (pick c))).card ≤ ell) :
    let different := fun c w => project c w ≠ project c (c (pick c))
    let rare := acc.filter fun c => (usable acc pick different c).card ≤ h
    Fintype.card Word * rare.card ≤ Fintype.card (Table Key Word) * q * (ell+h) := by
  classical
  intro different
  apply rare_auxiliary_centers P q budget zero acc pick selected different ell h
  intro c hc
  let center := c (pick c)
  let rest := alternatives acc pick c \ usable acc pick different c
  have fresh : center ∉ rest := by
    intro mem
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp mem).1).2.1 rfl
  have subset : insert center rest ⊆ Finset.univ.filter (fun w => project c w = project c center) := by
    intro w hw
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hw with same | mem
    · rw [same]
    · obtain ⟨alt, unusable⟩ := Finset.mem_sdiff.mp mem
      by_contra unequal
      exact unusable ((mem_usable acc pick different c w).mpr ⟨alt, unequal⟩)
  have size := (Finset.card_le_card subset).trans (fiber c hc)
  simpa only [Finset.card_insert_of_notMem fresh] using size

abbrev TransferBlock (reps : Nat) := Fin reps → BindingDigest

/-- All repeated direct SHA answers for one signed limb. The verifier uses
exactly their leading bits, in repetition order. -/
def limbChallenge {reps : Nat} (bits : Nat) (fits : bits ≤ 256) (block : TransferBlock reps) :=
  fun i => (splitRawWord bits (by omega) (prefixWord (by decide : 256 ≤ 384) (block i))).1

theorem limbChallenge_fiber {reps bits : Nat} (fits : bits ≤ 256) (original : TransferBlock reps) :
    (Finset.univ.filter fun w => limbChallenge bits fits w = limbChallenge bits fits original).card ≤
      (2 ^ (256-bits)) ^ reps := by
  classical
  let base := 2 ^ (256-bits)
  have pos : 0 < base := Nat.two_pow_pos _
  let tail := fun (w : TransferBlock reps) (i : Fin reps) => (⟨(w i).val % base,
    Nat.mod_lt _ pos⟩ : Fin base)
  have bound := Finset.card_le_card_of_injOn (s := Finset.univ.filter
      (fun w => limbChallenge bits fits w = limbChallenge bits fits original))
    (t := (Finset.univ : Finset (Fin reps → Fin base))) tail (fun _ _ => Finset.mem_univ _)
  rw [← show (Finset.univ : Finset (Fin reps → Fin base)).card = (2 ^ (256-bits)) ^ reps by simp [base]]
  apply bound
  intro u hu v hv same
  funext i
  apply Fin.ext
  have pq := congrArg Fin.val (congrFun ((Finset.mem_filter.mp hu).2.trans
    (Finset.mem_filter.mp hv).2.symm) i)
  change ((splitRawWord bits _ _).1).val = ((splitRawWord bits _ _).1).val at pq
  rw [transferPrefix_value bits fits (u i), transferPrefix_value bits fits (v i)] at pq
  have pt := congrArg Fin.val (congrFun same i)
  change (u i).val % base = (v i).val % base at pt
  change (u i).val / base = (v i).val / base at pq
  calc
    _ = (u i).val % base + base * ((u i).val / base) := (Nat.mod_add_div _ _).symm
    _ = _ := by rw [pt, pq]
    _ = _ := Nat.mod_add_div _ _

/-- For an adaptive program on limb-block addresses, the mass of accepting
originals lacking any same-address accepted partner with a different
transfer challenge is at most q / 2^(bits*reps). This is the finite count;
routing the physical SHA program to this interface is a separate step. -/
theorem limb_without_partner {A : Type} {reps bits : Nat} (fits : bits ≤ 256)
    (P : OracleComp (Key →ₒ TransferBlock reps) A) (q : Nat) (budget : IsQueryBoundP P (fun _ => True) q)
    (acc : Finset (Table Key (TransferBlock reps))) (pick : Table Key (TransferBlock reps) → Key)
    (selected : ∀ c ∈ acc, pick c ∈ visitSet P c) :
    let different := fun (c : Table Key (TransferBlock reps)) w =>
      limbChallenge bits fits w ≠ limbChallenge bits fits (c (pick c))
    let rare := acc.filter fun c => (usable acc pick different c).card ≤ 0
    Fintype.card (TransferBlock reps) * rare.card ≤
      Fintype.card (Table Key (TransferBlock reps)) * q * (2 ^ (256-bits)) ^ reps := by
  simpa only [Nat.add_zero] using projected_auxiliary_centers P q budget (fun _ => 0) acc pick
    selected (fun _ => limbChallenge bits fits) ((2 ^ (256-bits)) ^ reps) 0
    (fun c _ => limbChallenge_fiber fits (c (pick c)))

end DeviceBinding.SharedShaReplay.ShakeFork.Counting
