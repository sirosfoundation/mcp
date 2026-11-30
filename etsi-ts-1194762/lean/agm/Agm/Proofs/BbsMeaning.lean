-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.BbsRep

/-!
# P3.6 Lemma L3 (the BBS signature): `bbsMeaning`

- `rel_rows`: the rows of a witness, `w₀·Ā + w₁·D = −B̄`, `w₂·D + Σ_k w_{3+k}·H_{u_k} = −Bv` and
  `C_b = w_{3+pos(k_b)}·Y_0 + w_{3+U+b}·Y_1`;
- `msgs_cidx`: the message at a committed index is the witness's entry (it is undisclosed);
- `bm_split`: `B(m) = Bv + Σ_k w_{3+k}·H_{u_k}`, so `B(m) = r3·D`;
- `pair_x`: with `W = x·BP2` and a nondegenerate pairing, the pairing check gives `x·Ā = B̄`, so
  `(x + e)·Ā = r1·D`;
- `bbsMeaning`: `bbsMeaningStatement` (`r1 = 0` gives `x = −e`; otherwise `D = ((x + e)/r1)·Ā` and
  `B(m) = (x + e)·A` with `A = (r3/r1)·Ā`, a signature if `A ≠ 0` and `B(m) = 0` otherwise).
-/

namespace Agm.Bbs

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]
variable {G2 GT : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

section noInst
omit [DecidableEq F] [DecidableEq G]

omit [Module F G] [Field F] in
/-- A sum over the undisclosed indexes as a sum over all indexes. -/
theorem sum_undisc (s : Stmt F G Ctx) (g : ℕ → G) :
    ∑ k ∈ range (nU s), g ((undisc s).getD k 0) =
      ∑ i ∈ range s.disclosed.length, if (s.disclosed.getD i none).isNone then g i else 0 := by
  rw [← sum_list_range, ← sum_list_range, ← sum_map_filter]
  have e : (List.range (nU s)).map (fun k => g ((undisc s).getD k 0)) = (undisc s).map g := by
    conv_rhs => rw [← map_range_getD (undisc s) 0]
    rw [List.map_map]
    rfl
  rw [e]
  rfl

/-- `B(m) = Bv + Σ_k w_{3+k}·H_{u_k}`. -/
theorem bm_split {s : Stmt F G Ctx} (w : Fin (cols s) → F) (hHL : s.H.length = s.disclosed.length) :
    Bm s (msgs s w) = Bv s + ∑ k ∈ range (nU s), getF w (3 + k) • s.H.getD ((undisc s).getD k 0) 0 := by
  have hml : s.H.length = (msgs s w).length := by simp [msgs, nL]
  have hS : ∑ k ∈ range (nU s), getF w (3 + k) • s.H.getD ((undisc s).getD k 0) 0 =
      ∑ i ∈ range s.H.length, if (s.disclosed.getD i none).isNone
        then getF w (3 + posU s i) • s.H.getD i 0 else 0 := by
    have e1 : ∑ k ∈ range (nU s), getF w (3 + k) • s.H.getD ((undisc s).getD k 0) 0 =
        ∑ k ∈ range (nU s), getF w (3 + posU s ((undisc s).getD k 0)) •
          s.H.getD ((undisc s).getD k 0) 0 :=
      Finset.sum_congr rfl fun k hk => by simp only [posU_getD s k (mem_range.mp hk)]
    rw [e1, sum_undisc s (fun i => getF w (3 + posU s i) • s.H.getD i 0), ← hHL]
  unfold Bm Bv
  rw [sum_zip_map _ _ 0 0 _ hml, sum_zip_map _ _ 0 none _ hHL, hS,
    add_assoc (s.P1 + s.domain • s.Q1), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < s.H.length := mem_range.mp hi
  have hm : (msgs s w).getD i 0 = (s.disclosed.getD i none).getD (getF w (3 + posU s i)) := by
    unfold msgs
    rw [getD_lt _ _ _ (by simp [nL]; omega)]
    simp
  simp only
  rw [hm]
  cases s.disclosed.getD i none <;> simp

end noInst

variable (pd : PairingData F G G2 GT)

local notation "Lb" => (lin (Ctx := Ctx) pd)

/-- The rows of a witness. -/
theorem rel_rows {s : Stmt F G Ctx} {π : Proof F} {w : Fin (cols s) → F}
    (hck : checks pd s π = true) (hrel : (Lb).Rel s π w) :
    getF w 0 • s.Abar + getF w 1 • s.D = -s.Bbar ∧
    getF w 2 • s.D + ∑ k ∈ range (nU s), getF w (3 + k) • s.H.getD ((undisc s).getD k 0) 0 =
      -Bv s ∧
    ∀ b < nC s, getF w (3 + posU s (s.cidx.getD b 0)) • s.Y0 + getF w (3 + nU s + b) • s.Y1 =
      s.C.getD b 0 := by
  obtain ⟨-, -, -, -, -, -, -, hCcidx, -, hcidx, -⟩ := checks_spec pd hck
  have hr := lin_rows pd s
  refine ⟨?_, ?_, fun b hb => ?_⟩
  · have e := (sum_row0 s (n := cols s) rfl w s.Abar s.D s.Y0 s.Y1
      (fun k => s.H.getD ((undisc s).getD k 0) 0)).symm.trans (hrel ⟨0, by omega⟩)
    rw [lin_target] at e
    exact e.trans (by simp [tentry])
  · have e := (sum_row1 s (n := cols s) rfl w s.Abar s.D s.Y0 s.Y1
      (fun k => s.H.getD ((undisc s).getD k 0) 0)).symm.trans (hrel ⟨1, by omega⟩)
    rw [lin_target] at e
    exact e.trans (by simp [tentry])
  · have e := (sum_rowC s (n := cols s) rfl w s.Abar s.D s.Y0 s.Y1
      (fun k => s.H.getD ((undisc s).getD k 0) 0) b hb
      (posU_lt s hCcidx hcidx b hb)).symm.trans (hrel ⟨2 + b, by omega⟩)
    rw [lin_target] at e
    exact e.trans (tentry_two _ _ _ b)

omit [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] in
/-- The message at a committed index is the witness's entry. -/
theorem msgs_cidx {s : Stmt F G Ctx} (w : Fin (cols s) → F) (hHL : s.H.length = s.disclosed.length)
    (hCcidx : s.C.length = s.cidx.length) (hcidx : ∀ j ∈ s.cidx, j ∈ undisc s) (b : ℕ)
    (hb : b < nC s) :
    (msgs s w).getD (s.cidx.getD b 0) 0 = getF w (3 + posU s (s.cidx.getD b 0)) := by
  have hm : s.cidx.getD b 0 ∈ undisc s := by
    refine hcidx _ ?_
    rw [getD_lt _ _ _ (by unfold nC at hb; omega)]
    exact List.getElem_mem _
  obtain ⟨hlt, hnone⟩ := undisc_mem s hm
  unfold msgs
  rw [getD_lt _ _ _ (by rw [List.length_map, List.length_range]; unfold nL; omega)]
  simp only [List.getElem_map, List.getElem_range, hnone, Option.getD_none]

omit [DecidableEq F] [DecidableEq G] [DecidableEq GT] in
/-- The pairing check with `W = x·BP2`: `x·Ā = B̄`. -/
theorem pair_x {x : F} {s : Stmt F G Ctx} (hW : pd.W = x • pd.bp2)
    (hnd : ∀ a : G, pd.pair a pd.bp2 = 0 → a = 0)
    (hpair : pd.pair s.Abar pd.W = pd.pair s.Bbar pd.bp2) : x • s.Abar = s.Bbar := by
  rw [← sub_eq_zero]
  apply hnd
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, ← map_smul (pd.pair s.Abar),
    ← hW, hpair, sub_self]

/-- **Lemma L3** (`bbsMeaningStatement`). -/
theorem bbsMeaning : bbsMeaningStatement (Ctx := Ctx) pd := by
  intro x s π w hW hnd hck hrel
  obtain ⟨hHL, -, -, -, -, -, -, hCcidx, -, hcidx, hA0, -, -, -, -, -, -, -, -, hpair⟩ :=
    checks_spec pd hck
  obtain ⟨r0, r1, rC⟩ := rel_rows pd hck hrel
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [msgs_cidx w hHL hCcidx hcidx b hb]
    exact (rC b hb).symm
  have hxA := pair_x pd hW hnd hpair
  have hBm : Bm s (msgs s w) = wR3 s w • s.D := by
    rw [bm_split w hHL]
    unfold wR3
    linear_combination (norm := module) r1
  have hA : (x + wE s w) • s.Abar = wR1 s w • s.D := by
    unfold wE wR1
    linear_combination (norm := module) r0 + hxA
  by_cases h1 : wR1 s w = 0
  · right; left
    rw [h1, zero_smul] at hA
    have h0 := (smul_eq_zero.mp hA).resolve_right hA0
    linear_combination h0
  · have hD : s.D = ((x + wE s w) / wR1 s w) • s.Abar := by
      rw [div_eq_mul_inv, mul_comm, mul_smul, hA, smul_smul, inv_mul_cancel₀ h1, one_smul]
    have hBm' : Bm s (msgs s w) = (x + wE s w) • sigA s w := by
      rw [hBm, hD, sigA, smul_smul, smul_smul]
      congr 1
      ring
    by_cases hs : sigA s w = 0
    · right; right
      rw [hBm', hs, smul_zero]
    · exact Or.inl ⟨hs, hBm'.symm⟩

end Agm.Bbs
