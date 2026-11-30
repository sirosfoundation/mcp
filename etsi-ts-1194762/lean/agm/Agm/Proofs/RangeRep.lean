-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.RangeLin

/-!
# P3.2 The range proof's explanation vectors and second challenge; `rangeLinForm`

- `repSound`: the explanation vectors of `Y_0`, `Y_1` and the `D_i` (positions `0`, `1`, `3 + i`
  of the hash input) give `M`, those of the `D_i` give `X`, those of the `A_i` and `B_i` the rows;
- `secondExists`: `c + 1` (the range checks constrain neither the responses nor the challenge);
- `rangeLinForm`: `rangeLinFormStatement`.
-/

namespace Agm.Range

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq G]

local notation "Lr" => (lin (F := F) (G := G) (Ctx := Ctx))

section rfl
variable (s : Stmt G Ctx)

theorem lin_groups (t : Commit G) : (Lr).groups s t = groups s t := rfl
theorem lin_baseRep (E : List (List F)) (j : Fin ((Lr).rows s)) (l : Fin ((Lr).cols s)) :
    (Lr).baseRep s E j l =
      entry (nK s) (eAt E 0) (eAt E 1) (fun i => eAt E (3 + i)) j.val l.val := rfl
theorem lin_targetRep (E : List (List F)) (j : Fin ((Lr).rows s)) :
    (Lr).targetRep s E j = eAt E (3 + (if j.val < nK s then j.val else j.val - nK s)) := rfl
theorem lin_rowRep (E : List (List F)) (j : Fin ((Lr).rows s)) :
    (Lr).rowRep s E j = if j.val < nK s then eAt E (3 + nK s + j.val)
      else eAt E (3 + 2 * nK s + (j.val - nK s)) := rfl

end rfl

theorem repSound : (Lr).RepSound := by
  intro B s π E hck hE
  have hlen := (checks_spec hck).2.2.1
  rw [lin_groups, fs_firstMsg] at hE
  rw [fs_firstMsg]
  have hev := explainsAll_eval hE
  have hz := explainsAll_zero hE
  have hr := lin_rows (F := F) s
  have lDi : (firstMsg (F := F) s π).Di.length = nK s := by simp [firstMsg, hlen]
  have lA : (firstMsg (F := F) s π).A.length = nK s := by simp [firstMsg, hlen]
  have lB : (firstMsg (F := F) s π).B.length = nK s := by simp [firstMsg, hlen]
  have lxs : (groups s (firstMsg (F := F) s π)).length = 3 + 3 * nK s := by
    simp only [groups, List.length_append, List.length_cons, List.length_nil, lDi, lA, lB]
    omega
  have v0 : evalV (eAt E 0) B = s.Y0 := by rw [hev 0 (by omega)]; rfl
  have v1 : evalV (eAt E 1) B = s.Y1 := by rw [hev 1 (by omega)]; rfl
  have vD : ∀ i < nK s, evalV (eAt E (3 + i)) B = (π.digits.map (·.1)).getD i 0 := by
    intro i hi
    rw [hev _ (by omega)]
    simp only [groups]
    rw [getD_append_lt _ _ _ _ (by simp [lDi, lA]; omega),
      getD_append_lt _ _ _ _ (by simp [lDi]; omega), getD_append_at _ _ _ 3 rfl]
    rfl
  have vA : ∀ i < nK s, evalV (eAt E (3 + nK s + i)) B = (firstMsg (F := F) s π).A.getD i 0 := by
    intro i hi
    rw [hev _ (by omega)]
    simp only [groups]
    rw [getD_append_lt _ _ _ _ (by simp [lDi, lA]; omega),
      getD_append_at _ _ _ (3 + nK s) (by simp [lDi]; omega)]
  have vB : ∀ i < nK s,
      evalV (eAt E (3 + 2 * nK s + i)) B = (firstMsg (F := F) s π).B.getD i 0 := by
    intro i hi
    rw [hev _ (by omega)]
    simp only [groups]
    rw [getD_append_at _ _ _ (3 + 2 * nK s) (by simp [lDi, lA]; omega)]
  refine ⟨fun j l => ?_, fun j => ?_, fun j => ?_,
    fun k hk => ⟨fun j l => ?_, fun j => ?_, fun j => ?_⟩⟩
  · rw [lin_baseRep, lin_base, lin_carry]
    have hj := j.isLt
    rw [show evalV (entry (nK s) (eAt E 0) (eAt E 1) (fun i => eAt E (3 + i)) j.val l.val) B =
        entry (nK s) (evalV (eAt E 0) B) (evalV (eAt E 1) B) (fun i => evalV (eAt E (3 + i)) B)
          j.val l.val from entry_map (fun u => evalV u B) (evalV_zero B) _ _ _ _ _ _, v0, v1]
    exact entry_congr _ _ _ _ _ vD _ _ (by omega)
  · rw [lin_targetRep, lin_target, lin_carry]
    have hj := j.isLt
    exact vD _ (by split_ifs <;> omega)
  · rw [lin_rowRep, lin_row]
    have hj := j.isLt
    split_ifs with h
    · exact vA _ h
    · exact vB _ (by omega)
  · have hz' : ∀ k', eAt E k' k = 0 := fun k' => hz k' k hk
    rw [lin_baseRep]
    rw [show entry (nK s) (eAt E 0) (eAt E 1) (fun i => eAt E (3 + i)) j.val l.val k =
        entry (nK s) (eAt E 0 k) (eAt E 1 k) (fun i => eAt E (3 + i) k) j.val l.val from
      entry_map (fun u : ℕ → F => u k) rfl _ _ _ _ _ _]
    simp only [hz']
    exact entry_zero _ _ _
  · rw [lin_targetRep]
    exact hz _ k hk
  · rw [lin_rowRep]
    split_ifs <;> exact hz _ k hk

omit [DecidableEq G] in
theorem sumCheck_fst (bs : List ℕ) (l : List (G × F × F × F)) :
    ((bs.zip l).map fun p => (p.1 : F) • p.2.1) =
      ((bs.zip (l.map (·.1))).map fun p => (p.1 : F) • p.2) := by
  rw [List.zip_map_right, List.map_map]
  rfl

theorem secondExists : (Lr).SecondExists := by
  intro s π w _ hck
  obtain ⟨h1, h2, h3, h4⟩ := checks_spec hck
  refine ⟨π.c + 1, by rw [fs_chal]; simp, ?_⟩
  show checks s _ = true
  simp only [checks, decide_eq_true_eq]
  refine ⟨h1, h2, by simp [lin_respond, h3], ?_⟩
  rw [sumCheck_fst, carry_respond, ← sumCheck_fst]
  exact h4

/-- **The range linear form is sound** (`rangeLinFormStatement`). -/
theorem rangeLinForm [Fintype F] : rangeLinFormStatement (F := F) (G := G) (Ctx := Ctx) :=
  ⟨verifier, respond, rowAssemble, repSound, fun _ => secondExists⟩

end Agm.Range
