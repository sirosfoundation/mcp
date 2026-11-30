-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.BbsLin

/-!
# P3.5a Bookkeeping for the BBS explanation vectors

- `evalV_entry`, `entry_apply`, `evalV_tentry`, `tentry_apply`: `evalV` and evaluation at a
  position commute with `entry` and `tentry`; `tentry_congr`, `tentry_zero`;
- `undisc_nodup`, `undisc_mem`, `undisc_getD_mem`, `posU_getD`, `nU_le`: the undisclosed indexes;
- `groups_getD`: the positions of the `H_j`, the `C_b`, `T1`, `T2` and the `C̃_b` in the hash input.
-/

namespace Agm.Bbs

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]

section lemmas
variable (s : Stmt F G Ctx)

theorem evalV_entry (B : List G) (a d y0 y1 : ℕ → F) (h : ℕ → ℕ → F) (j l : ℕ) :
    evalV (entry s a d y0 y1 h j l) B =
      entry s (evalV a B) (evalV d B) (evalV y0 B) (evalV y1 B) (fun k => evalV (h k) B) j l :=
  entry_map s (fun u => evalV u B) (evalV_zero B) a d y0 y1 h j l

omit [AddCommGroup G] [Module F G] in
theorem entry_apply (a d y0 y1 : ℕ → F) (h : ℕ → ℕ → F) (j l i : ℕ) :
    entry s a d y0 y1 h j l i = entry s (a i) (d i) (y0 i) (y1 i) (fun k => h k i) j l :=
  entry_map s (fun u : ℕ → F => u i) rfl a d y0 y1 h j l

omit [Field F] [AddCommGroup G] [Module F G] in
theorem tentry_map' {α β : Type} [Neg α] [Neg β] (φ : α → β) (hn : ∀ x, φ (-x) = -φ x)
    (bbar bv : α) (c : ℕ → α) (j : ℕ) :
    φ (tentry bbar bv c j) = tentry (φ bbar) (φ bv) (fun b => φ (c b)) j := by
  unfold tentry
  split_ifs <;> first | rfl | exact hn _

theorem evalV_tentry (B : List G) (bbar bv : ℕ → F) (c : ℕ → ℕ → F) (j : ℕ) :
    evalV (tentry bbar bv c j) B = tentry (evalV bbar B) (evalV bv B) (fun b => evalV (c b) B) j :=
  tentry_map' (fun u => evalV u B) (fun u => map_neg (evalVLin B) u) bbar bv c j

omit [AddCommGroup G] [Module F G] in
theorem tentry_apply (bbar bv : ℕ → F) (c : ℕ → ℕ → F) (j i : ℕ) :
    tentry bbar bv c j i = tentry (bbar i) (bv i) (fun b => c b i) j :=
  tentry_map' (fun u : ℕ → F => u i) (fun _ => rfl) bbar bv c j

omit [Field F] [AddCommGroup G] [Module F G] in
theorem tentry_congr {α : Type} [Neg α] (bbar bv : α) (c c' : ℕ → α) (n : ℕ)
    (hc : ∀ b < n, c b = c' b) (j : ℕ) (hj : j < 2 + n) :
    tentry bbar bv c j = tentry bbar bv c' j := by
  unfold tentry
  split_ifs <;> first | rfl | exact hc _ (by omega)

omit [Field F] [AddCommGroup G] [Module F G] in
theorem tentry_zero {α : Type} [NegZeroClass α] (j : ℕ) : tentry (0 : α) 0 (fun _ => 0) j = 0 := by
  unfold tentry
  split_ifs <;> simp

omit [Field F] [AddCommGroup G] [Module F G] in
theorem undisc_nodup : (undisc s).Nodup := List.nodup_range.filter _

omit [Field F] [AddCommGroup G] [Module F G] in
theorem undisc_mem {j : ℕ} (h : j ∈ undisc s) :
    j < s.disclosed.length ∧ s.disclosed.getD j none = none := by
  unfold undisc at h
  rw [List.mem_filter, List.mem_range] at h
  exact ⟨h.1, Option.isNone_iff_eq_none.mp h.2⟩

omit [Field F] [AddCommGroup G] [Module F G] in
theorem undisc_getD_mem (k : ℕ) (hk : k < nU s) : (undisc s).getD k 0 ∈ undisc s := by
  rw [getD_lt _ _ _ hk]
  exact List.getElem_mem _

omit [Field F] [AddCommGroup G] [Module F G] in
theorem posU_getD (k : ℕ) (hk : k < nU s) : posU s ((undisc s).getD k 0) = k := by
  unfold posU
  rw [getD_lt _ _ _ hk]
  exact (undisc_nodup s).idxOf_getElem k hk

omit [Field F] [AddCommGroup G] [Module F G] in
theorem nU_le : nU s ≤ s.disclosed.length := by
  unfold nU undisc
  exact (List.length_filter_le _ _).trans (by simp)

omit [Field F] [Module F G] in
/-- The positions in the hash input. -/
theorem groups_getD (t : Commit G) :
    (∀ i < nL s, (groups s t).getD (7 + i) 0 = s.H.getD i 0) ∧
    (∀ b < nC s, (groups s t).getD (7 + nL s + b) 0 = s.C.getD b 0) ∧
    (groups s t).getD (7 + nL s + nC s) 0 = t.T1 ∧
    (groups s t).getD (8 + nL s + nC s) 0 = t.T2 ∧
    ∀ b, (groups s t).getD (9 + nL s + nC s + b) 0 = t.Ct.getD b 0 := by
  unfold groups
  refine ⟨fun i hi => ?_, fun b hb => ?_, ?_, ?_, fun b => ?_⟩
  · unfold nL at hi
    rw [getD_append_lt _ _ _ _ (by simp ; omega), getD_append_lt _ _ _ _ (by simp ; omega),
      getD_append_lt _ _ _ _ (by simp ; omega), getD_append_at _ _ _ 7 rfl]
  · unfold nC at hb
    rw [getD_append_lt _ _ _ _ (by simp [nL] ; omega),
      getD_append_lt _ _ _ _ (by simp [nL] ; omega),
      getD_append_at _ _ _ (7 + nL s) (by simp [nL] ; omega)]
  · rw [getD_append_lt _ _ _ _ (by simp [nL, nC] ; omega),
      show 7 + nL s + nC s = 7 + nL s + nC s + 0 from rfl,
      getD_append_at _ _ _ (7 + nL s + nC s) (by simp [nL, nC] ; omega)]
    rfl
  · rw [getD_append_lt _ _ _ _ (by simp [nL, nC] ; omega),
      show 8 + nL s + nC s = 7 + nL s + nC s + 1 by omega,
      getD_append_at _ _ _ (7 + nL s + nC s) (by simp [nL, nC] ; omega)]
    rfl
  · rw [getD_append_at _ _ _ (9 + nL s + nC s) (by simp [nL, nC] ; omega)]

end lemmas

end Agm.Bbs
