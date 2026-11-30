-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.Env
import Agm.Proofs.InstCommon

/-!
# P5.1 The honest environment's rows are right (`honestEnvFaithful`)

`rowEvalLin g t` is `rowEval · g t` as a linear map. The row of `g` evaluates to `g`
(`rowEval_gRow`), the unit row of slot `k` to the `k`-th challenge element (`rowEval_unitRow`),
so `genRow k` to `genVal g t k`, and `issuerB` commutes with linear maps (`issuerB_map`): the row
of an issued `A = (x + e)⁻¹·B(msgs)` evaluates to `A`.
-/

namespace Agm.Bbs

open OracleComp OracleSpec

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]

/-- `rowEval · g t` as a linear map. -/
def rowEvalLin {ι : Type} [Fintype ι] (g : G) (t : ι → G) : (Option ι → F) →ₗ[F] G where
  toFun ρ := rowEval ρ g t
  map_add' a b := by
    simp only [rowEval, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c a := by
    simp only [rowEval, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add,
      Finset.smul_sum]

theorem rowEval_gRow {n : ℕ} (g : G) (t : Fin n → G) :
    rowEval (gRow : Option (Fin n) → F) g t = g := by
  simp [rowEval, gRow]

theorem rowEval_unitRow {n : ℕ} (g : G) (t : Fin n → G) (k : ℕ) :
    rowEval (unitRow k : Option (Fin n) → F) g t = tAt t k := by
  unfold rowEval unitRow tAt
  simp only [zero_smul, zero_add, ite_smul, one_smul]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨k, h⟩ (fun b _ hb => by
      rw [ite_eq_right (fun e => hb (Fin.ext e))]) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

theorem rowEval_genRow {n : ℕ} (g : G) (t : Fin n → G) (k : ℕ) :
    rowEval (genRow k : Option (Fin n) → F) g t = genVal g t k := by
  unfold genRow genVal
  split_ifs
  · exact rowEval_gRow g t
  · exact rowEval_unitRow g t _

omit [AddCommGroup G] [Module F G] in
/-- `issuerB` commutes with linear maps. -/
theorem issuerB_map {α β : Type} [AddCommGroup α] [Module F α] [AddCommGroup β] [Module F β]
    (φ : α →ₗ[F] β) (ip : IssuerParams F) (gv : ℕ → α) (msgs : List F) :
    φ (issuerB ip gv msgs) = issuerB ip (fun k => φ (gv k)) msgs := by
  unfold issuerB
  rw [map_add, map_add, map_smul, map_list_sum, List.map_map]
  congr 2
  exact List.map_congr_left fun p _ => map_smul φ _ _

variable [DecidableEq F] [DecidableEq Lbl] [SampleableType F]

/-- The rows of one step's new elements are right. -/
theorem honestEnv_step_rows (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) (g : G)
    (t : Fin (n0 + nh) → G) (r : EReq F Lbl) (σ : HState F Lbl)
    (z : (ERep r × List (G × (Option (Fin (n0 + nh)) → F))) × HState F Lbl)
    (hz : z ∈ support (((honestEnv ip x n0 nh genLbl).step g t r).run σ)) :
    ∀ p ∈ z.1.2, rowEval p.2 g t = p.1 := by
  intro p hp
  cases r with
  | h2c l =>
      simp only [honestEnv, StateT.run] at hz
      split at hz
      · simp only [support_pure] at hz
        subst hz
        simp at hp
      · simp only [support_pure] at hz
        subst hz
        simp only [List.mem_singleton] at hp
        subst hp
        exact rowEval_unitRow g t _
  | issue msgs =>
      simp only [honestEnv, StateT.run] at hz
      split at hz
      · simp only [support_pure] at hz
        subst hz
        simp at hp
      · obtain ⟨e, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
        split at hz
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          simp at hp
        · simp only [support_pure, Set.mem_singleton_iff] at hz
          subst hz
          simp only [List.mem_singleton] at hp
          subst hp
          show (rowEvalLin g t) ((x + e)⁻¹ • issuerB ip (fun k => genRow k) msgs) = _
          rw [map_smul, issuerB_map]
          congr 2
          funext k
          exact rowEval_genRow g t k
  | coins n =>
      simp only [honestEnv, StateT.run] at hz
      obtain ⟨v, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      simp at hp

/-- **The honest environment's rows are right** (`honestEnvFaithfulStatement`). -/
theorem honestEnvFaithful (ip : IssuerParams F) (x : F) (n0 nh : ℕ) (genLbl : List Lbl) :
    honestEnvFaithfulStatement (G := G) ip x n0 nh genLbl := by
  refine ⟨fun g t p hp => ?_, fun g t r σ z hz p hp =>
    honestEnv_step_rows ip x n0 nh genLbl g t r σ z hz p hp⟩
  simp only [honestEnv, List.mem_cons, List.mem_map, List.mem_range] at hp
  rcases hp with rfl | ⟨k, _, rfl⟩
  · exact rowEval_gRow g t
  · exact rowEval_unitRow g t k

end Agm.Bbs
