-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RangeRep
import Mathlib.Data.Nat.Size

/-!
# P3.3 Lemma L4 (bits and range): `rangeMeaning`

- `rel_rows`: the rows of digit `i` of a witness, `D_i = b_i·Y_0 + s_i·Y_1` and
  `b_i·D_i + t_i·Y_1 = D_i`;
- `bit_rel`: hence `b_i(1 − b_i)·Y_0 − (t_i − (1 − b_i)s_i)·Y_1 = 0`;
- `bitRel_some`: a digit that is not a bit gives an explicit nonzero relation;
- `bases_sum`: `range_bases(n)` sums to `n` (`n ≥ 1`), so a sum of bases over bits is at most
  `n` (no wraparound);
- `bitRel_none_spec`: if every digit is a bit, `v ≤ hi − lo` and `D = Y_0·(lo + v) + Y_1·s′` (the
  sum check `Σ β_i·D_i = D − Y_0·lo`);
- `rangeMeaning`: `rangeMeaningStatement`.
-/

namespace Agm.Range

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G]

local notation "Lr" => (lin (F := F) (G := G) (Ctx := Ctx))

section

/-- The two rows of digit `i` of a witness. -/
theorem rel_rows {s : Stmt G Ctx} {π : Proof F G} {w : Fin ((Lr).cols s) → F} (hrel : (Lr).Rel s π w)
    (i : ℕ) (hi : i < nK s) :
    bit s w i • s.Y0 + opening s w i • s.Y1 = (π.digits.map (·.1)).getD i 0 ∧
      bit s w i • (π.digits.map (·.1)).getD i 0 + tOpen s w i • s.Y1 =
        (π.digits.map (·.1)).getD i 0 := by
  have hr := lin_rows (F := F) s
  constructor
  · have h := hrel ⟨i, by omega⟩
    simp only [lin_base, lin_target, lin_carry, hi, ite_true] at h
    rw [sum_entry_lo s _ _ _ _ i hi] at h
    exact h
  · have h := hrel ⟨nK s + i, by omega⟩
    simp only [lin_base, lin_target, lin_carry] at h
    rw [sum_entry_hi s _ _ _ _ i hi, ite_eq_right (show ¬ (nK s + i < nK s) by omega),
      Nat.add_sub_cancel_left] at h
    exact h

/-- A digit's quadratic relation. -/
theorem bit_rel {s : Stmt G Ctx} {π : Proof F G} {w : Fin ((Lr).cols s) → F} (hrel : (Lr).Rel s π w)
    (i : ℕ) (hi : i < nK s) :
    (bit s w i * (1 - bit s w i)) • s.Y0 +
      (-(tOpen s w i - (1 - bit s w i) * opening s w i)) • s.Y1 = 0 := by
  obtain ⟨h1, h2⟩ := rel_rows hrel i hi
  rw [← h1] at h2
  have e : (bit s w i * (1 - bit s w i)) • s.Y0 +
      (-(tOpen s w i - (1 - bit s w i) * opening s w i)) • s.Y1 =
      (bit s w i • s.Y0 + opening s w i • s.Y1) -
        (bit s w i • (bit s w i • s.Y0 + opening s w i • s.Y1) + tOpen s w i • s.Y1) := by
    module
  rw [e, h2, sub_self]

end

variable [DecidableEq F]

/-- A digit that is not a bit: an explicit nonzero relation between `Y_0` and `Y_1`. -/
theorem bitRel_some {s : Stmt G Ctx} {π : Proof F G} {w : Fin ((Lr).cols s) → F}
    (hrel : (Lr).Rel s π w) {a c : F} (h : bitRel s w = some (a, c)) :
    a ≠ 0 ∧ a • s.Y0 + c • s.Y1 = 0 := by
  unfold bitRel at h
  obtain ⟨i, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  rw [List.mem_range] at hi
  simp only at hf
  by_cases hb : bit s w i * (1 - bit s w i) ≠ 0
  · rw [ite_eq_left hb, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    exact ⟨hb, bit_rel hrel i hi⟩
  · rw [ite_eq_right hb] at hf
    exact absurd hf (Option.some_ne_none _).symm

/-- No digit fails to be a bit. -/
theorem bits_of_none {s : Stmt G Ctx} {w : Fin ((Lr).cols s) → F} (h : bitRel s w = none) (i : ℕ)
    (hi : i < nK s) : bit s w i = 0 ∨ bit s w i = 1 := by
  unfold bitRel at h
  rw [List.findSome?_eq_none_iff] at h
  have h' := h i (List.mem_range.mpr hi)
  simp only at h'
  by_cases hb : bit s w i * (1 - bit s w i) ≠ 0
  · rw [ite_eq_left hb] at h'
    exact absurd h' (Option.some_ne_none _)
  · rw [not_not, mul_eq_zero, sub_eq_zero] at hb
    exact hb.imp id Eq.symm

theorem geom_two (m : ℕ) : ((List.range m).map (2 ^ ·)).sum + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      simp only [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, pow_succ]
      omega

/-- `range_bases(n)` sums to `n` for `n ≥ 1`. -/
theorem bases_sum (n : ℕ) (hn : 0 < n) : (bases n).sum = n := by
  have hp : 2 ^ (Nat.size n - 1) ≤ n := by
    by_contra h
    push Not at h
    have h1 : Nat.size n ≤ Nat.size n - 1 := Nat.size_le.mpr h
    have h2 : 0 < Nat.size n := Nat.size_pos.mpr hn
    omega
  have hg := geom_two (Nat.size n - 1)
  simp only [bases, List.sum_append, List.sum_cons, List.sum_nil]
  omega

omit [DecidableEq F] in
/-- The sum check: `D = Y_0·lo + Σ β_i·D_i`. -/
theorem sum_check {s : Stmt G Ctx} {π : Proof F G} (hck : checks (F := F) s π = true) :
    s.D = (s.lo : F) • s.Y0 + ∑ i ∈ range (nK s),
      ((bases (s.hi - s.lo)).getD i 0 : F) • (π.digits.map (·.1)).getD i 0 := by
  obtain ⟨-, -, hlen, h4⟩ := checks_spec hck
  rw [sumCheck_fst, sum_zip_map _ _ 0 0 _ (by simp [hlen]; rfl)] at h4
  rw [← sub_eq_iff_eq_add', ← h4]
  rfl

/-- **Every digit a bit**: no wraparound, and `D` opens to `lo + v`. -/
theorem bitRel_none_spec {s : Stmt G Ctx} {π : Proof F G} {w : Fin ((Lr).cols s) → F}
    (hck : checks (F := F) s π = true) (hrel : (Lr).Rel s π w) (h : bitRel s w = none) :
    (∀ i < nK s, bit s w i = 0 ∨ bit s w i = 1) ∧ vOf s w ≤ s.hi - s.lo ∧
      s.D = ((s.lo + vOf s w : ℕ) : F) • s.Y0 + svOf s w • s.Y1 := by
  have hbits := bits_of_none h
  obtain ⟨hlt, -, -, -⟩ := checks_spec hck
  refine ⟨hbits, ?_, ?_⟩
  · have hle : vOf s w ≤ ((List.range (nK s)).map fun i => (bases (s.hi - s.lo)).getD i 0).sum := by
      unfold vOf
      rw [sum_list_range, sum_list_range]
      exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    rw [show nK s = (bases (s.hi - s.lo)).length from rfl, map_range_getD,
      bases_sum _ (by omega)] at hle
    exact hle
  · rw [sum_check hck]
    rw [Finset.sum_congr rfl fun i hi => by rw [← (rel_rows hrel i (mem_range.mp hi)).1]]
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul]
    have hv : ((vOf s w : ℕ) : F) =
        ∑ i ∈ range (nK s), ((bases (s.hi - s.lo)).getD i 0 : F) * bit s w i := by
      unfold vOf
      rw [Nat.cast_list_sum, List.map_map, sum_list_range]
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases hbits i (mem_range.mp hi) with hb | hb <;> simp [hb]
    have hs : svOf s w = ∑ i ∈ range (nK s), ((bases (s.hi - s.lo)).getD i 0 : F) * opening s w i := by
      unfold svOf
      rw [sum_list_range]
    rw [Nat.cast_add, add_smul, hv, hs, add_assoc]

/-- **Lemma L4** (`rangeMeaningStatement`). -/
theorem rangeMeaning : rangeMeaningStatement (F := F) (G := G) (Ctx := Ctx) := by
  intro s π w hck hrel
  cases hb : bitRel s w with
  | some p =>
      right
      obtain ⟨a, c⟩ := p
      exact ⟨a, c, rfl, bitRel_some hrel hb⟩
  | none => exact Or.inl (bitRel_none_spec hck hrel hb)

end Agm.Range
