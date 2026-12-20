-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.InstCommon
import Agm.Bbs.Lin

/-!
# P3.4 The BBS proof as a linear form: verifier, responses, rows

The first three conditions of `bbsLinFormStatement`: `verifier` (`T1`, `T2` and the `C̃_b` are the
rows `M z − c X`), `respond` and `rowAssemble`. `sum_row0`, `sum_row1` and `sum_rowC` evaluate the
rows of `M z` for any `z`; `checks_spec` unpacks the checks.
-/

namespace Agm.Bbs

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]
variable {G2 GT : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

section entries
omit [DecidableEq F] [DecidableEq G]
variable (s : Stmt F G Ctx)

section noModule
omit [Field F] [AddCommGroup G] [Module F G]

theorem entry_map {α β : Type} [Zero α] [Zero β] (φ : α → β) (h0 : φ 0 = 0) (a d y0 y1 : α)
    (h : ℕ → α) (j l : ℕ) :
    φ (entry s a d y0 y1 h j l) = entry s (φ a) (φ d) (φ y0) (φ y1) (fun k => φ (h k)) j l := by
  unfold entry
  split_ifs <;> first | rfl | exact h0

theorem entry_congr {α : Type} [Zero α] (a d y0 y1 : α) (h h' : ℕ → α)
    (hh : ∀ k < nU s, h k = h' k) (j l : ℕ) :
    entry s a d y0 y1 h j l = entry s a d y0 y1 h' j l := by
  unfold entry
  split_ifs <;> first | rfl | exact hh _ (by omega)

theorem entry_zero {α : Type} [Zero α] (j l : ℕ) : entry s (0 : α) 0 0 0 (fun _ => 0) j l = 0 := by
  unfold entry
  split_ifs <;> rfl

theorem entry_row0 {α : Type} [Zero α] (a d y0 y1 : α) (h : ℕ → α) (l : ℕ) :
    entry s a d y0 y1 h 0 l = if l = 0 then a else if l = 1 then d else 0 := by
  simp [entry]

theorem entry_row1 {α : Type} [Zero α] (a d y0 y1 : α) (h : ℕ → α) (l : ℕ) :
    entry s a d y0 y1 h 1 l = if l = 2 then d else if 3 ≤ l ∧ l < 3 + nU s then h (l - 3) else 0 := by
  simp [entry]

theorem entry_rowC {α : Type} [Zero α] (a d y0 y1 : α) (h : ℕ → α) (b l : ℕ) :
    entry s a d y0 y1 h (2 + b) l = if l = 3 + posU s (s.cidx.getD b 0) then y0
      else if l = 3 + nU s + b then y1 else 0 := by
  unfold entry
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem tentry_two {α : Type} [Neg α] (bbar bv : α) (c : ℕ → α) (b : ℕ) :
    tentry bbar bv c (2 + b) = c b := by
  unfold tentry
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

end noModule

/-- Row `T1` of `M z`: `z_0·Ā + z_1·D`. -/
theorem sum_row0 {n : ℕ} (hn : n = 3 + nU s + nC s) (z : Fin n → F) (a d y0 y1 : G) (h : ℕ → G) :
    ∑ l : Fin n, z l • entry s a d y0 y1 h 0 l.val = getF z 0 • a + getF z 1 • d := by
  rw [sum_fin_getF z (fun l => entry s a d y0 y1 h 0 l), Finset.sum_eq_add 0 1 (by omega)]
  · simp [entry_row0]
  · intro c _ hc
    simp [entry_row0, hc.1, hc.2]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

/-- Row `T2` of `M z`: `z_2·D + Σ_k z_{3+k}·h_k`. -/
theorem sum_row1 {n : ℕ} (hn : n = 3 + nU s + nC s) (z : Fin n → F) (a d y0 y1 : G) (h : ℕ → G) :
    ∑ l : Fin n, z l • entry s a d y0 y1 h 1 l.val =
      getF z 2 • d + ∑ k ∈ range (nU s), getF z (3 + k) • h k := by
  subst hn
  rw [sum_fin_getF z (fun l => entry s a d y0 y1 h 1 l), Finset.sum_range_add,
    Finset.sum_range_add]
  have h3 : ∑ x ∈ range 3, getF z x • entry s a d y0 y1 h 1 x = getF z 2 • d := by
    simp [Finset.sum_range_succ, entry_row1]
  have hm : ∑ x ∈ range (nU s), getF z (3 + x) • entry s a d y0 y1 h 1 (3 + x) =
      ∑ k ∈ range (nU s), getF z (3 + k) • h k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [entry_row1, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  have ht : ∑ x ∈ range (nC s), getF z (3 + nU s + x) • entry s a d y0 y1 h 1 (3 + nU s + x) = 0 :=
    Finset.sum_eq_zero fun b _ => by
      rw [entry_row1, ite_eq_right (by omega), ite_eq_right (by omega), smul_zero]
  rw [h3, hm, ht, add_zero]

/-- Row `C̃_b` of `M z`: `z_{3+pos(k_b)}·Y_0 + z_{3+U+b}·Y_1`. -/
theorem sum_rowC {n : ℕ} (hn : n = 3 + nU s + nC s) (z : Fin n → F) (a d y0 y1 : G) (h : ℕ → G)
    (b : ℕ) (hb : b < nC s) (hp : posU s (s.cidx.getD b 0) < nU s) :
    ∑ l : Fin n, z l • entry s a d y0 y1 h (2 + b) l.val =
      getF z (3 + posU s (s.cidx.getD b 0)) • y0 + getF z (3 + nU s + b) • y1 := by
  rw [sum_fin_getF z (fun l => entry s a d y0 y1 h (2 + b) l),
    Finset.sum_eq_add (3 + posU s (s.cidx.getD b 0)) (3 + nU s + b) (by omega)]
  · rw [entry_rowC, entry_rowC, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]
  · intro c _ hc
    rw [entry_rowC, ite_eq_right hc.1, ite_eq_right hc.2, smul_zero]
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
  · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm

end entries

variable (pd : PairingData F G G2 GT)

local notation "Lb" => (lin (Ctx := Ctx) pd)

section rfl
variable (s : Stmt F G Ctx)

theorem lin_rows : (Lb).rows s = 2 + nC s := rfl
theorem lin_cols : (Lb).cols s = 3 + nU s + nC s := rfl
theorem fs_firstMsg (π : Proof F) : (fs (Ctx := Ctx) pd).firstMsg s π = firstMsg s π := rfl
theorem fs_chal (π : Proof F) : (fs (Ctx := Ctx) pd).chal s π = π.c := rfl
theorem lin_carry (π : Proof F) : (Lb).carry s π = [] := rfl
theorem lin_base (ds : List G) (j : Fin ((Lb).rows s)) (l : Fin ((Lb).cols s)) :
    (Lb).base s ds j l =
      entry s s.Abar s.D s.Y0 s.Y1 (fun k => s.H.getD ((undisc s).getD k 0) 0) j.val l.val := rfl
theorem lin_target (ds : List G) (j : Fin ((Lb).rows s)) :
    (Lb).target s ds j = tentry s.Bbar (Bv s) (fun b => s.C.getD b 0) j.val := rfl
theorem lin_resp (π : Proof F) (l : Fin ((Lb).cols s)) :
    (Lb).resp s π l =
      if l.val = 0 then π.ehat else if l.val = 1 then π.r1hat else if l.val = 2 then π.r3hat
      else if l.val < 3 + nU s then π.mhat.getD (l.val - 3) 0
      else π.shat.getD (l.val - 3 - nU s) 0 := rfl
theorem lin_assemble (ds : List G) (v : Fin ((Lb).rows s) → G) :
    (Lb).assemble s ds v = ⟨getF v 0, getF v 1, (List.range (nC s)).map fun b => getF v (2 + b)⟩ :=
  rfl
theorem lin_row (t : Commit G) (j : Fin ((Lb).rows s)) :
    (Lb).row s t j = if j.val = 0 then t.T1 else if j.val = 1 then t.T2
      else t.Ct.getD (j.val - 2) 0 := rfl
theorem lin_respond (π : Proof F) (c : F) (z : Fin ((Lb).cols s) → F) :
    (Lb).respond s π c z = ⟨getF z 0, getF z 1, getF z 2,
      (List.range (nU s)).map (fun k => getF z (3 + k)),
      (List.range (nC s)).map (fun b => getF z (3 + nU s + b)), c⟩ := rfl

end rfl

/-- The checks, unpacked. -/
theorem checks_spec {s : Stmt F G Ctx} {π : Proof F} (h : checks pd s π = true) :
    s.H.length = s.disclosed.length ∧ s.H.length ≤ 2 ^ 64 - 2 ∧ s.C.length ≤ 2 ^ 64 - 2 ∧
    s.C.length ≤ (undisc s).length ∧ s.cidx.Pairwise (· < ·) ∧ π.c ≠ 0 ∧
    π.mhat.length = (undisc s).length ∧
    s.C.length = s.cidx.length ∧ π.shat.length = s.C.length ∧ (∀ j ∈ s.cidx, j ∈ undisc s) ∧
    s.Abar ≠ 0 ∧ s.Bbar ≠ 0 ∧ s.D ≠ 0 ∧ (∀ x ∈ s.C, x ≠ 0) ∧
    π.ehat ≠ 0 ∧ π.r1hat ≠ 0 ∧ π.r3hat ≠ 0 ∧ (∀ x ∈ π.mhat, x ≠ 0) ∧ (∀ x ∈ π.shat, x ≠ 0) ∧
    pd.pair s.Abar pd.W = pd.pair s.Bbar pd.bp2 := by
  simp only [checks, decide_eq_true_eq] at h
  exact h

omit [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] in
/-- A committed index has its position among the undisclosed indexes. -/
theorem posU_lt (s : Stmt F G Ctx) (hCcidx : s.C.length = s.cidx.length)
    (hcidx : ∀ j ∈ s.cidx, j ∈ undisc s) (b : ℕ) (hb : b < nC s) :
    posU s (s.cidx.getD b 0) < nU s := by
  have hm : s.cidx.getD b 0 ∈ s.cidx := by
    rw [getD_lt _ _ _ (by unfold nC at hb; omega)]
    exact List.getElem_mem _
  exact List.idxOf_lt_length_of_mem (hcidx _ hm)

/-- The responses of a proof. -/
theorem getF_resp (s : Stmt F G Ctx) (π : Proof F) :
    getF ((Lb).resp s π) 0 = π.ehat ∧ getF ((Lb).resp s π) 1 = π.r1hat ∧
      getF ((Lb).resp s π) 2 = π.r3hat ∧
      (∀ k < nU s, getF ((Lb).resp s π) (3 + k) = π.mhat.getD k 0) ∧
      ∀ b < nC s, getF ((Lb).resp s π) (3 + nU s + b) = π.shat.getD b 0 := by
  have hc := lin_cols pd s
  refine ⟨?_, ?_, ?_, fun k hk => ?_, fun b hb => ?_⟩
  · rw [getF_lt _ _ (by omega), lin_resp]; rfl
  · rw [getF_lt _ _ (by omega), lin_resp]; rfl
  · rw [getF_lt _ _ (by omega), lin_resp]; rfl
  · rw [getF_lt _ _ (by omega), lin_resp]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [getF_lt _ _ (by omega), lin_resp]
    simp only
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), show 3 + nU s + b - 3 - nU s = b by omega]

theorem verifier : (Lb).Verifier := by
  intro s π hck
  obtain ⟨-, -, -, -, -, -, hmlen, hCcidx, -, hcidx, -⟩ := checks_spec pd hck
  obtain ⟨e0, e1, e2, em, es⟩ := getF_resp pd s π
  have hr := lin_rows pd s
  rw [lin_assemble, fs_firstMsg, fs_chal]
  simp only [firstMsg, Commit.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [getF_lt _ 0 (by omega)]
    simp only [lin_base, lin_target]
    rw [sum_row0 s (lin_cols pd s), e0, e1]
    simp [tentry]
    abel
  · rw [getF_lt _ 1 (by omega)]
    simp only [lin_base, lin_target]
    have hS : ∑ k ∈ range (nU s), getF ((Lb).resp s π) (3 + k) • s.H.getD ((undisc s).getD k 0) 0 =
        ∑ k ∈ range (nU s), π.mhat.getD k 0 • s.H.getD ((undisc s).getD k 0) 0 :=
      Finset.sum_congr rfl fun k hk => by rw [em k (mem_range.mp hk)]
    rw [sum_row1 s (lin_cols pd s), e2, sum_zip_map _ _ 0 0 _ hmlen.symm, hS]
    simp [tentry]
    abel
  · refine List.map_congr_left fun b hb => ?_
    have hb' : b < nC s := List.mem_range.mp hb
    rw [getF_lt _ (2 + b) (by omega)]
    simp only [lin_base, lin_target]
    rw [sum_rowC s (lin_cols pd s) _ _ _ _ _ _ b hb' (posU_lt s hCcidx hcidx b hb'),
      em _ (posU_lt s hCcidx hcidx b hb'), es b hb', tentry_two]

theorem respond : (Lb).Respond := by
  intro s π c z _
  refine ⟨rfl, ?_, rfl⟩
  funext l
  have hl := l.isLt
  have hc := lin_cols pd s
  rw [lin_resp, lin_respond]
  simp only
  split_ifs with h0 h1 h2 h3
  · have := getF_val z l; rwa [h0] at this
  · have := getF_val z l; rwa [h1] at this
  · have := getF_val z l; rwa [h2] at this
  · rw [getD_lt _ _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show 3 + (l.val - 3) = l.val by omega, getF_val]
  · rw [getD_lt _ _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show 3 + nU s + (l.val - 3 - nU s) = l.val by omega, getF_val]

theorem rowAssemble : (Lb).RowAssemble := by
  intro s gs v
  funext j
  have hj := j.isLt
  have hr := lin_rows pd s
  rw [lin_row, lin_assemble]
  simp only
  split_ifs with h0 h1
  · have := getF_val v j; rwa [h0] at this
  · have := getF_val v j; rwa [h1] at this
  · rw [getD_lt _ _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show 2 + (j.val - 2) = j.val by omega, getF_val]

end Agm.Bbs
