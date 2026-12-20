-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.InstCommon
import Agm.Range.Lin

/-!
# P3.1 The range proof as a linear form (`rangeLinForm`)

The five conditions of `rangeLinFormStatement`: the verifier in linear form (`verifier`), the
responses (`respond`), the rows (`rowAssemble`), the explanation vectors (`repSound`) and a second
challenge (`secondExists`: the range checks constrain neither the responses nor the challenge, so
`c + 1` works). `sum_entry_lo` and `sum_entry_hi` evaluate the rows `A_i` and `B_i` of `M z`.
-/

namespace Agm.Range

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G]

local notation "Lr" => (lin (F := F) (G := G) (Ctx := Ctx))

section rfl
variable (s : Stmt G Ctx)

theorem lin_rows : (Lr).rows s = 2 * nK s := rfl
theorem lin_cols : (Lr).cols s = 3 * nK s := rfl
theorem fs_firstMsg (π : Proof F G) : (fs (F := F) (G := G) (Ctx := Ctx)).firstMsg s π = firstMsg s π :=
  rfl
theorem fs_chal (π : Proof F G) : (fs (F := F) (G := G) (Ctx := Ctx)).chal s π = π.c := rfl

theorem lin_carry (π : Proof F G) : (Lr).carry s π = π.digits.map (·.1) := rfl
theorem lin_base (ds : List G) (j : Fin ((Lr).rows s)) (l : Fin ((Lr).cols s)) :
    (Lr).base s ds j l = entry (nK s) s.Y0 s.Y1 (fun i => ds.getD i 0) j.val l.val := rfl
theorem lin_target (ds : List G) (j : Fin ((Lr).rows s)) :
    (Lr).target s ds j = ds.getD (if j.val < nK s then j.val else j.val - nK s) 0 := rfl
theorem lin_resp (π : Proof F G) (l : Fin ((Lr).cols s)) :
    (Lr).resp s π l = (let d := π.digits.getD (l.val / 3) (0, 0, 0, 0)
      if l.val % 3 = 0 then d.2.1 else if l.val % 3 = 1 then d.2.2.1 else d.2.2.2) := rfl
theorem lin_assemble (ds : List G) (v : Fin ((Lr).rows s) → G) :
    (Lr).assemble s ds v = ⟨ds, (List.range (nK s)).map (getF v),
      (List.range (nK s)).map fun i => getF v (nK s + i)⟩ := rfl
theorem lin_row (t : Commit G) (j : Fin ((Lr).rows s)) :
    (Lr).row s t j = if j.val < nK s then t.A.getD j.val 0 else t.B.getD (j.val - nK s) 0 := rfl
theorem lin_respond (π : Proof F G) (c : F) (z : Fin ((Lr).cols s) → F) :
    (Lr).respond s π c z = ⟨c, π.digits.mapIdx fun i d =>
      (d.1, getF z (3 * i), getF z (3 * i + 1), getF z (3 * i + 2))⟩ := rfl

end rfl

theorem checks_spec {s : Stmt G Ctx} {π : Proof F G} (h : checks (F := F) s π = true) :
    s.lo < s.hi ∧ s.hi < 2 ^ 32 ∧ π.digits.length = nK s ∧
      (((bases (s.hi - s.lo)).zip π.digits).map fun p => (p.1 : F) • p.2.1).sum =
        s.D - (s.lo : F) • s.Y0 := by
  simp only [checks, decide_eq_true_eq] at h
  exact h

theorem entry_map {α β : Type} [Zero α] [Zero β] (φ : α → β) (h0 : φ 0 = 0) (k : ℕ) (y0 y1 : α)
    (di : ℕ → α) (j l : ℕ) :
    φ (entry k y0 y1 di j l) = entry k (φ y0) (φ y1) (fun i => φ (di i)) j l := by
  unfold entry
  split_ifs <;> first | rfl | exact h0

theorem entry_congr {α : Type} [Zero α] (k : ℕ) (y0 y1 : α) (di di' : ℕ → α)
    (h : ∀ i < k, di i = di' i) (j l : ℕ) (hj : j < 2 * k) :
    entry k y0 y1 di j l = entry k y0 y1 di' j l := by
  unfold entry
  split_ifs <;> first | rfl | exact h _ (by omega)

theorem entry_zero {α : Type} [Zero α] (k j l : ℕ) : entry k (0 : α) 0 (fun _ => 0) j l = 0 := by
  unfold entry
  split_ifs <;> rfl

/-- Row `A_i` of `M z`: `z_{3i}·Y_0 + z_{3i+1}·Y_1`. -/
theorem sum_entry_lo (s : Stmt G Ctx) (z : Fin ((Lr).cols s) → F) (y0 y1 : G) (di : ℕ → G) (i : ℕ)
    (hi : i < nK s) :
    ∑ l : Fin ((Lr).cols s), z l • entry (nK s) y0 y1 di i l.val =
      getF z (3 * i) • y0 + getF z (3 * i + 1) • y1 := by
  rw [sum_fin_getF z (fun l => entry (nK s) y0 y1 di i l),
    Finset.sum_eq_add (3 * i) (3 * i + 1) (by omega)]
  · simp [entry, hi]
  · intro c _ hc
    simp [entry, hi, hc.1, hc.2]
  · intro h; exact absurd (Finset.mem_range.mpr (by have := lin_cols (F := F) s; omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by have := lin_cols (F := F) s; omega)) h

/-- Row `B_i` of `M z`: `z_{3i}·D_i + z_{3i+2}·Y_1`. -/
theorem sum_entry_hi (s : Stmt G Ctx) (z : Fin ((Lr).cols s) → F) (y0 y1 : G) (di : ℕ → G) (i : ℕ)
    (hi : i < nK s) :
    ∑ l : Fin ((Lr).cols s), z l • entry (nK s) y0 y1 di (nK s + i) l.val =
      getF z (3 * i) • di i + getF z (3 * i + 2) • y1 := by
  rw [sum_fin_getF z (fun l => entry (nK s) y0 y1 di (nK s + i) l),
    Finset.sum_eq_add (3 * i) (3 * i + 2) (by omega)]
  · simp [entry]
  · intro c _ hc
    simp [entry, hc.1, hc.2]
  · intro h; exact absurd (Finset.mem_range.mpr (by have := lin_cols (F := F) s; omega)) h
  · intro h; exact absurd (Finset.mem_range.mpr (by have := lin_cols (F := F) s; omega)) h

/-- The responses of digit `i`. -/
theorem getF_resp (s : Stmt G Ctx) (π : Proof F G) (i : ℕ) (hi : i < nK s) :
    getF ((Lr).resp s π) (3 * i) = (π.digits.getD i (0, 0, 0, 0)).2.1 ∧
      getF ((Lr).resp s π) (3 * i + 1) = (π.digits.getD i (0, 0, 0, 0)).2.2.1 ∧
      getF ((Lr).resp s π) (3 * i + 2) = (π.digits.getD i (0, 0, 0, 0)).2.2.2 := by
  have hc := lin_cols (F := F) s
  have h0 : 3 * i + 2 < (Lr).cols s := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [getF_lt _ _ (by omega), lin_resp]
    simp only [show 3 * i / 3 = i by omega, show 3 * i % 3 = 0 by omega, ite_true]
  · rw [getF_lt _ _ (by omega), lin_resp]
    simp only [show (3 * i + 1) / 3 = i by omega, show (3 * i + 1) % 3 = 1 by omega]
    rfl
  · rw [getF_lt _ _ h0, lin_resp]
    simp only [show (3 * i + 2) / 3 = i by omega, show (3 * i + 2) % 3 = 2 by omega]
    rfl

theorem verifier : (Lr).Verifier := by
  intro s π hck
  have hlen := (checks_spec hck).2.2.1
  rw [lin_assemble, fs_firstMsg, fs_chal]
  simp only [firstMsg, lin_carry, Commit.mk.injEq, true_and]
  have hr := lin_rows (F := F) s
  have hrow : ∀ i, i < nK s → i < (Lr).rows s := fun i hi => by omega
  have hrow' : ∀ i, i < nK s → nK s + i < (Lr).rows s := fun i hi => by omega
  constructor
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.length_map] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < nK s := hlen ▸ h1
    rw [getF_lt _ _ (hrow i hi)]
    simp only [lin_base, lin_target, hi, ite_true]
    rw [sum_entry_lo s _ _ _ _ i hi]
    obtain ⟨e1, e2, -⟩ := getF_resp s π i hi
    rw [e1, e2, getD_lt _ _ _ h1, getD_lt _ _ _ (by simpa using h1)]
    simp
  · apply List.ext_getElem (by simp [hlen])
    intro i h1 h2
    simp only [List.length_map] at h1
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < nK s := hlen ▸ h1
    rw [getF_lt _ _ (hrow' i hi)]
    simp only [lin_base, lin_target]
    rw [sum_entry_hi s _ _ _ _ i hi]
    obtain ⟨e1, -, e3⟩ := getF_resp s π i hi
    rw [e1, e3, getD_lt _ _ _ h1, ite_eq_right (by omega), show nK s + i - nK s = i by omega,
      getD_lt _ _ _ (by simpa using h1)]
    simp [sub_smul]
    abel

/-- The respond proof keeps the digit commitments. -/
theorem carry_respond (s : Stmt G Ctx) (π : Proof F G) (c : F) (z : Fin ((Lr).cols s) → F) :
    ((Lr).respond s π c z).digits.map (·.1) = π.digits.map (·.1) := by
  rw [lin_respond]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_mapIdx]

theorem respond : (Lr).Respond := by
  intro s π c z hck
  have hlen := (checks_spec hck).2.2.1
  refine ⟨carry_respond s π c z, ?_, rfl⟩
  funext l
  have hl : l.val / 3 < π.digits.length := by
    have := l.isLt; have := lin_cols (F := F) s; omega
  have hl' : l.val / 3 < ((Lr).respond s π c z).digits.length := by simpa [lin_respond] using hl
  have hd : ((Lr).respond s π c z).digits.getD (l.val / 3) (0, 0, 0, 0) =
      ((π.digits[l.val / 3]'hl).1, getF z (3 * (l.val / 3)), getF z (3 * (l.val / 3) + 1),
        getF z (3 * (l.val / 3) + 2)) := by
    rw [getD_lt _ _ _ hl']
    simp [lin_respond, List.getElem_mapIdx]
  rw [lin_resp, hd]
  simp only
  split_ifs with h0 h1
  · rw [show 3 * (l.val / 3) = l.val by omega, getF_val]
  · rw [show 3 * (l.val / 3) + 1 = l.val by omega, getF_val]
  · rw [show 3 * (l.val / 3) + 2 = l.val by omega, getF_val]

theorem rowAssemble : (Lr).RowAssemble := by
  intro s gs v
  funext j
  have hj := j.isLt
  have := lin_rows (F := F) s
  rw [lin_row, lin_assemble]
  split_ifs with h
  · rw [getD_lt _ _ _ (by simpa using h)]
    simp [getF_val]
  · rw [getD_lt _ _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
    rw [show nK s + (j.val - nK s) = j.val by omega, getF_val]

end Agm.Range
