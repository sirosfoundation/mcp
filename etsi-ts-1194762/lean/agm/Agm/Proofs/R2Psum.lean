-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.EnvFaithful
import Agm.Proofs.InstCommon

/-!
# P5.11 Positional sums of rows

`psum p v rows = Σ_j v_{p+j}·rows_j`; `translate_eq_psum` (`translate` is `psum 0`), `psum_append`,
and the coordinates of a run of unit rows (`psum_units_some`, `psum_units_none`). With well-formed
issuer parameters, the row of `B(m)` is `0` at `g`'s coordinate and above the generators' slots,
and `1` at `P1`'s slot (`issuerB_none`, `issuerB_high`, `issuerB_P1`; `issuerB_congr`).
-/

namespace Agm.Bbs
open Finset

variable {F : Type} [Field F] {ι : Type}

/-- `Σ_j v_{p+j}·rows_j`, the positional combination of rows from position `p`. -/
def psum (p : ℕ) (v : List F) : List (Option ι → F) → Option ι → F
  | [] => 0
  | ρ :: rs => v.getD p 0 • ρ + psum (p + 1) v rs

theorem psum_nil_v (p : ℕ) (rows : List (Option ι → F)) : psum p ([] : List F) rows = 0 := by
  induction rows generalizing p with
  | nil => rfl
  | cons ρ rs ih => simp [psum, ih]

theorem psum_shift (p : ℕ) (a : F) (v : List F) (rows : List (Option ι → F)) :
    psum (p + 1) (a :: v) rows = psum p v rows := by
  induction rows generalizing p with
  | nil => rfl
  | cons ρ rs ih => simp [psum, ih]

theorem translate_eq_psum (v : List F) (rows : List (Option ι → F)) :
    translate v rows = psum 0 v rows := by
  induction rows generalizing v with
  | nil => funext i; simp [translate, psum]
  | cons ρ rs ih =>
      cases v with
      | nil => funext i; simp [translate, psum_nil_v]
      | cons a v =>
          rw [psum, psum_shift, ← ih v]
          funext i
          simp [translate]

theorem psum_append (p : ℕ) (v : List F) (l1 l2 : List (Option ι → F)) :
    psum p v (l1 ++ l2) = psum p v l1 + psum (p + l1.length) v l2 := by
  induction l1 generalizing p with
  | nil => simp [psum]
  | cons ρ rs ih => simp [psum, ih, add_assoc, Nat.add_comm 1]

theorem psum_units_some (q : ℕ) (v : List F) {N : ℕ} (i : Fin N) :
    ∀ n, psum q v ((List.range n).map (unitRow (n := N))) (some i) =
      if i.val < n then v.getD (q + i.val) 0 else 0
  | 0 => by simp [psum]
  | n + 1 => by
      rw [List.range_succ, List.map_append, psum_append, Pi.add_apply, psum_units_some q v i n]
      simp only [List.length_map, List.length_range, List.map_cons, List.map_nil, psum,
        Pi.add_apply, Pi.smul_apply, Pi.zero_apply, unitRow, smul_eq_mul, add_zero]
      by_cases h : i.val < n
      · simp [h, show ¬ i.val = n by omega, show i.val < n + 1 by omega]
      · by_cases h' : i.val = n
        · simp [h']
        · simp [h, h', show ¬ i.val < n + 1 by omega]

theorem psum_units_none (q : ℕ) (v : List F) {N : ℕ} :
    ∀ n, psum q v ((List.range n).map (unitRow (n := N))) none = 0
  | 0 => by simp [psum]
  | n + 1 => by
      rw [List.range_succ, List.map_append, psum_append, Pi.add_apply, psum_units_none q v n]
      simp [psum, unitRow]

section issuer

theorem issuerB_congr {α : Type} [AddCommGroup α] [Module F α] (ip : IssuerParams F)
    (gv gv' : ℕ → α) (msgs : List F) (h : ∀ k ∈ ip.iP1 :: ip.iQ1 :: ip.iH, gv k = gv' k) :
    issuerB ip gv msgs = issuerB ip gv' msgs := by
  unfold issuerB
  rw [h ip.iP1 (by simp), h ip.iQ1 (by simp)]
  congr 2
  refine List.map_congr_left fun p hp => ?_
  rw [h p.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.of_mem_zip hp).1))]

theorem issuerB_point {N : ℕ} (ip : IssuerParams F) (msgs : List F) (o : Option (Fin N)) :
    issuerB ip (fun k => (genRow k : Option (Fin N) → F)) msgs o =
      issuerB ip (fun k => (genRow k : Option (Fin N) → F) o) msgs :=
  issuerB_map (LinearMap.proj (R := F) (φ := fun _ : Option (Fin N) => F) o) ip _ msgs

theorem issuerB_zero (ip : IssuerParams F) (msgs : List F) : issuerB ip (fun _ => (0 : F)) msgs = 0 := by
  simp [issuerB]

variable {n0 : ℕ} {ip : IssuerParams F}

theorem issuerB_none {N : ℕ} (hwf : ip.WF n0) (msgs : List F) :
    issuerB ip (fun k => (genRow k : Option (Fin N) → F)) msgs none = 0 := by
  rw [issuerB_point, issuerB_congr ip _ (fun _ => 0) msgs fun k hk => ?_, issuerB_zero]
  have := (hwf.2 k hk).1
  simp [genRow, unitRow, show k ≠ 0 by omega]

theorem issuerB_high {N : ℕ} (hwf : ip.WF n0) (msgs : List F) (i : Fin N) (hi : n0 ≤ i.val) :
    issuerB ip (fun k => (genRow k : Option (Fin N) → F)) msgs (some i) = 0 := by
  rw [issuerB_point, issuerB_congr ip _ (fun _ => 0) msgs fun k hk => ?_, issuerB_zero]
  have := hwf.2 k hk
  simp [genRow, unitRow, show k ≠ 0 by omega, show i.val ≠ k - 1 by omega]

theorem issuerB_P1 {N : ℕ} (hwf : ip.WF n0) (msgs : List F) (i : Fin N) (hi : i.val + 1 = ip.iP1) :
    issuerB ip (fun k => (genRow k : Option (Fin N) → F)) msgs (some i) = 1 := by
  rw [issuerB_point, issuerB_congr ip _ (fun k => if k = ip.iP1 then 1 else 0) msgs fun k hk => ?_]
  · obtain ⟨hnd, -⟩ := hwf
    rw [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hQ, hH⟩, -⟩ := hnd
    unfold issuerB
    simp only [ite_true, ite_eq_right (Ne.symm hQ), smul_zero, add_zero]
    have : ((ip.iH.zip msgs).map fun p => p.2 • (if p.1 = ip.iP1 then (1 : F) else 0)) =
        (ip.iH.zip msgs).map fun _ => 0 := List.map_congr_left fun p hp => by
      have hne : p.1 ≠ ip.iP1 := fun e => hH (e ▸ (List.of_mem_zip hp).1)
      rw [ite_eq_right hne, smul_zero]
    rw [this]
    simp
  · have := (hwf.2 k hk).1
    simp only [genRow, unitRow, show k ≠ 0 by omega, ite_false]
    by_cases h : k = ip.iP1
    · simp [h, show i.val = ip.iP1 - 1 by omega]
    · simp [h, show i.val ≠ k - 1 by omega]

end issuer

end Agm.Bbs
