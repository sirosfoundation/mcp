-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.BbsIndex

/-!
# P3.5 The BBS proof's explanation vectors and second challenge; `bbsLinForm`

- `repSound`: the explanation vectors evaluate to `M`, `X` and the rows, and vanish beyond `B`;
- `secondExists`: with `N ≥ 2^66 > cols + 2`, some `c′` avoids `c`, `0` and the one root of each
  new response, so the second proof passes the checks;
- `bbsLinForm`: `bbsLinFormStatement`.
-/

namespace Agm.Bbs

open Finset

variable {F G Ctx : Type} [Field F] [AddCommGroup G] [Module F G]
variable {G2 GT : Type} [AddCommGroup G2] [Module F G2] [AddCommGroup GT] [Module F GT]
variable [DecidableEq F] [DecidableEq G] [DecidableEq GT]

variable (pd : PairingData F G G2 GT)

local notation "Lb" => (lin (Ctx := Ctx) pd)

section rfl
variable (s : Stmt F G Ctx)

theorem lin_groups (t : Commit G) : (Lb).groups s t = groups s t := rfl
theorem lin_baseRep (E : List (List F)) (j : Fin ((Lb).rows s)) (l : Fin ((Lb).cols s)) :
    (Lb).baseRep s E j l = entry s (eAt E 4) (eAt E 6) (eAt E 2) (eAt E 3)
      (fun k => eAt E (7 + (undisc s).getD k 0)) j.val l.val := rfl
theorem lin_targetRep (E : List (List F)) (j : Fin ((Lb).rows s)) :
    (Lb).targetRep s E j = tentry (eAt E 5)
      (eAt E 0 + s.domain • eAt E 1 +
        ((List.range (nL s)).map fun i => (s.disclosed.getD i none).getD 0 • eAt E (7 + i)).sum)
      (fun b => eAt E (7 + nL s + b)) j.val := rfl
theorem lin_rowRep (E : List (List F)) (j : Fin ((Lb).rows s)) :
    (Lb).rowRep s E j =
      if j.val = 0 then eAt E (7 + nL s + nC s) else if j.val = 1 then eAt E (8 + nL s + nC s)
      else eAt E (9 + nL s + nC s + (j.val - 2)) := rfl

end rfl

theorem repSound : (Lb).RepSound := by
  intro B s π E hck hE
  obtain ⟨hHL, -⟩ := checks_spec pd hck
  rw [lin_groups, fs_firstMsg] at hE
  rw [fs_firstMsg]
  have hev := explainsAll_eval hE
  have hz := explainsAll_zero hE
  have hr := lin_rows pd s
  have lxs : (groups s (firstMsg s π)).length = 9 + nL s + nC s + nC s := by
    simp [groups, firstMsg, nL, nC]; omega
  obtain ⟨gH, gC, gT1, gT2, gCt⟩ := groups_getD s (firstMsg s π)
  have v : ∀ k < 7, evalV (eAt E k) B = (groups s (firstMsg s π)).getD k 0 :=
    fun k hk => hev k (by omega)
  have vP1 : evalV (eAt E 0) B = s.P1 := by rw [v 0 (by omega)]; rfl
  have vQ1 : evalV (eAt E 1) B = s.Q1 := by rw [v 1 (by omega)]; rfl
  have vY0 : evalV (eAt E 2) B = s.Y0 := by rw [v 2 (by omega)]; rfl
  have vY1 : evalV (eAt E 3) B = s.Y1 := by rw [v 3 (by omega)]; rfl
  have vA : evalV (eAt E 4) B = s.Abar := by rw [v 4 (by omega)]; rfl
  have vBb : evalV (eAt E 5) B = s.Bbar := by rw [v 5 (by omega)]; rfl
  have vD : evalV (eAt E 6) B = s.D := by rw [v 6 (by omega)]; rfl
  have vH : ∀ i < nL s, evalV (eAt E (7 + i)) B = s.H.getD i 0 :=
    fun i hi => by rw [hev _ (by omega), gH i hi]
  have vC : ∀ b < nC s, evalV (eAt E (7 + nL s + b)) B = s.C.getD b 0 :=
    fun b hb => by rw [hev _ (by omega), gC b hb]
  have vBv : evalV (eAt E 0 + s.domain • eAt E 1 +
      ((List.range (nL s)).map fun i => (s.disclosed.getD i none).getD 0 • eAt E (7 + i)).sum) B =
      Bv s := by
    rw [evalV_add, evalV_add, evalV_smul, vP1, vQ1, sum_list_range, evalV_sum]
    simp only [evalV_smul]
    rw [Finset.sum_congr rfl fun i hi => by rw [vH i (mem_range.mp hi)]]
    unfold Bv
    rw [sum_zip_map s.H s.disclosed 0 none _ hHL]
    rfl
  refine ⟨fun j l => ?_, fun j => ?_, fun j => ?_,
    fun k hk => ⟨fun j l => ?_, fun j => ?_, fun j => ?_⟩⟩
  · rw [lin_baseRep, lin_base, evalV_entry, vA, vD, vY0, vY1]
    refine entry_congr s _ _ _ _ _ _ (fun k hk => vH _ ?_) _ _
    have := (undisc_mem s (undisc_getD_mem s k hk)).1
    unfold nL
    omega
  · have hj := j.isLt
    rw [lin_targetRep, lin_target, evalV_tentry, vBb, vBv]
    exact tentry_congr _ _ _ _ (nC s) (fun b hb => vC b hb) _ (by omega)
  · rw [lin_rowRep, lin_row]
    have hj := j.isLt
    split_ifs with h0 h1
    · rw [hev _ (by omega), gT1]
    · rw [hev _ (by omega), gT2]
    · rw [hev _ (by omega), gCt]
  · have hz' : ∀ k', eAt E k' k = 0 := fun k' => hz k' k hk
    rw [lin_baseRep, entry_apply]
    simp only [hz']
    exact entry_zero s _ _
  · have hz' : ∀ k', eAt E k' k = 0 := fun k' => hz k' k hk
    rw [lin_targetRep, tentry_apply]
    simp only [Pi.add_apply, Pi.smul_apply, hz', smul_zero, add_zero, sum_list_range,
      Finset.sum_apply, Finset.sum_const_zero]
    exact tentry_zero _
  · rw [lin_rowRep]
    split_ifs <;> exact hz _ k hk

/-- A good second challenge exists for `N ≥ 2^66`. -/
theorem secondExists [Fintype F] (hF : 2 ^ 66 ≤ Fintype.card F) : (Lb).SecondExists := by
  intro s π w _ hck
  obtain ⟨hHL, hHb, hCb, hCU, hpw, hc0, hmlen, hCcidx, hslen, hcidx, hA0, hB0, hD0, hC0, he0, hr10,
    hr30, hm0, hs0, hpair⟩ := checks_spec pd hck
  have hc := lin_cols pd s
  have hresp : ∀ l : Fin ((Lb).cols s), (Lb).resp s π l ≠ 0 := by
    intro l
    have hl := l.isLt
    rw [lin_resp]
    split_ifs with h0 h1 h2 h3
    · exact he0
    · exact hr10
    · exact hr30
    · refine hm0 _ ?_
      rw [getD_lt _ _ _ (by rw [hmlen]; unfold nU at h3; omega)]
      exact List.getElem_mem _
    · refine hs0 _ ?_
      rw [getD_lt _ _ _ (by rw [hslen]; unfold nC at hc; omega)]
      exact List.getElem_mem _
  set S : Finset F := insert π.c (insert 0 (Finset.univ.image fun l : Fin ((Lb).cols s) =>
    π.c - (Lb).resp s π l / w l)) with hSdef
  have hcard : S.card < Fintype.card F := by
    have h1 : S.card ≤ (insert 0 (Finset.univ.image fun l : Fin ((Lb).cols s) =>
        π.c - (Lb).resp s π l / w l)).card + 1 := Finset.card_insert_le _ _
    have h2 := Finset.card_insert_le (0 : F) (Finset.univ.image fun l : Fin ((Lb).cols s) =>
      π.c - (Lb).resp s π l / w l)
    have h3 := Finset.card_image_le (s := (Finset.univ : Finset (Fin ((Lb).cols s))))
      (f := fun l => π.c - (Lb).resp s π l / w l)
    simp only [Finset.card_univ, Fintype.card_fin] at h3
    have hU := nU_le s
    have h64 : (2 : ℕ) ^ 64 = 18446744073709551616 := by norm_num
    have h66 : (2 : ℕ) ^ 66 = 73786976294838206464 := by norm_num
    have hHb' := hHb
    have hCb' := hCb
    have hF' := hF
    rw [h64] at hHb' hCb'
    rw [h66] at hF'
    unfold nC at hc
    omega
  obtain ⟨c', -, hc'⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := S) (t := Finset.univ)
    (by rwa [Finset.card_univ])
  rw [hSdef, Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hc'
  push Not at hc'
  obtain ⟨hcc, hc0', himg⟩ := hc'
  rw [fs_chal]
  refine ⟨c', hcc, ?_⟩
  have hz : ∀ l : Fin ((Lb).cols s), (Lb).resp s π l + (c' - π.c) * w l ≠ 0 := by
    intro l h
    by_cases hw : w l = 0
    · rw [hw, mul_zero, add_zero] at h
      exact hresp l h
    · apply himg l (Finset.mem_univ _)
      have e : (Lb).resp s π l / w l = π.c - c' := by
        rw [div_eq_iff hw]
        linear_combination h
      rw [e]
      ring
  have hcol : ∀ l, l < (Lb).cols s →
      getF (fun l => (Lb).resp s π l + (c' - π.c) * w l) l ≠ 0 :=
    fun l hl => by rw [getF_lt _ _ hl]; exact hz _
  show checks pd s _ = true
  unfold checks
  refine decide_true_of _ ?_
  rw [lin_respond]
  refine ⟨hHL, hHb, hCb, hCU, hpw, hc0', by simp [nU], hCcidx, by simp [nC], hcidx, hA0, hB0, hD0,
    hC0, hcol 0 (by omega), hcol 1 (by omega), hcol 2 (by omega), ?_, ?_, hpair⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact hcol _ (by rw [List.mem_range] at hk; omega)
  · intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact hcol _ (by rw [List.mem_range] at hb; omega)

/-- **The BBS linear form is sound** (`bbsLinFormStatement`). -/
theorem bbsLinForm [Fintype F] : bbsLinFormStatement (Ctx := Ctx) pd :=
  ⟨verifier pd, respond pd, rowAssemble pd, repSound pd, secondExists pd⟩

end Agm.Bbs
