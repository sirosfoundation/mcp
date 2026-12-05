-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaXmd
import DeviceBinding.MixedChallenge

/-! # Lifting an observed BBS scalar back to its XMD word

A native scalar response exposes the reduction modulo the BLS group order.
A simulator draws only a bounded quotient to reconstruct a full 48-byte word.
-/
namespace DeviceBinding.SharedShaXmd
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024

abbrev BbsResidue := Fin bbsScalarOrder

private theorem bbsPositive : 0 < bbsScalarOrder := by decide
private theorem bbsFits : bbsScalarOrder ≤ 2 ^ 384 := by decide

def residueOf (w : FieldWord) : BbsResidue :=
  ⟨bbsScalarView w, Nat.mod_lt _ bbsPositive⟩

/-- Largest possible quotient among 384-bit words with this residue. -/
def scalarMaxQuot (y : BbsResidue) : Nat := (2 ^ 384 - 1 - y.val) / bbsScalarOrder

def wordAtQuot (y : BbsResidue) (j : Fin (scalarMaxQuot y + 1)) : FieldWord :=
  ⟨y.val + j.val * bbsScalarOrder, by
    have hj := (Nat.le_div_iff_mul_le bbsPositive).mp (show j.val ≤ scalarMaxQuot y by omega)
    have hy := y.isLt.trans_le bbsFits
    omega⟩

@[simp] theorem wordAtQuot_residue (y : BbsResidue) (j : Fin (scalarMaxQuot y + 1)) :
    residueOf (wordAtQuot y j) = y := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt y.isLt)

private def wordQuot (y : BbsResidue) (w : FieldWord) (hw : residueOf w = y) :
    Fin (scalarMaxQuot y + 1) :=
  ⟨w.val / bbsScalarOrder, by
    have h := congrArg Fin.val hw
    change w.val % bbsScalarOrder = y.val at h
    have sum := Nat.mod_add_div w.val bbsScalarOrder
    rw [h, Nat.mul_comm bbsScalarOrder] at sum
    have hlt := w.isLt
    apply Nat.lt_succ_of_le
    exact (Nat.le_div_iff_mul_le bbsPositive).mpr (by omega)⟩

def scalarQuotEquiv (y : BbsResidue) :
    Fin (scalarMaxQuot y + 1) ≃ {w : FieldWord // residueOf w = y} where
  toFun j := ⟨wordAtQuot y j, wordAtQuot_residue y j⟩
  invFun w := wordQuot y w.val w.property
  left_inv j := by
    apply Fin.ext
    change (y.val + j.val * bbsScalarOrder) / bbsScalarOrder = j.val
    rw [Nat.add_mul_div_right _ _ bbsPositive, Nat.div_eq_of_lt y.isLt, Nat.zero_add]
  right_inv w := by
    apply Subtype.ext
    apply Fin.ext
    have h := congrArg Fin.val w.property
    change w.val.val % bbsScalarOrder = y.val at h
    change y.val + w.val.val / bbsScalarOrder * bbsScalarOrder = w.val.val
    rw [← h, Nat.mul_comm]
    exact Nat.mod_add_div _ _

noncomputable def liftScalar (y : BbsResidue) : ProbComp FieldWord :=
  wordAtQuot y <$> ($ᵗ Fin (scalarMaxQuot y + 1))

theorem liftScalar_residue (y : BbsResidue) (w : FieldWord) (h : w ∈ support (liftScalar y)) :
    residueOf w = y := by
  rw [liftScalar, support_map] at h
  obtain ⟨j, _, rfl⟩ := h
  exact wordAtQuot_residue _ _

private theorem residueCount (y : BbsResidue) :
    (Finset.univ.filter (fun w : FieldWord => residueOf w = y)).card = scalarMaxQuot y + 1 := by
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_congr (scalarQuotEquiv y)).symm

private theorem liftScalar_mass (y : BbsResidue) (w : FieldWord) :
    Pr{let x ← liftScalar y}[x = w] =
      if residueOf w = y then ((scalarMaxQuot y + 1 : Nat) : ℝ≥0∞)⁻¹ else 0 := by
  rw [liftScalar, prEvent_map]
  by_cases hw : residueOf w = y
  · rw [ite_eq_left hw]
    let j := (scalarQuotEquiv y).symm ⟨w, hw⟩
    have eq (i : Fin (scalarMaxQuot y + 1)) : wordAtQuot y i = w ↔ i = j := by
      change ((scalarQuotEquiv y i).val = (⟨w, hw⟩ : {w : FieldWord // residueOf w = y}).val) ↔ _
      rw [← Subtype.ext_iff, Equiv.eq_symm_apply]
    simp_rw [eq]
    simpa only [Fintype.card_fin] using SampleableType.prEvent_uniformSample_eq_singleton j
  · rw [ite_eq_right hw]
    have hn (i : Fin (scalarMaxQuot y + 1)) : wordAtQuot y i ≠ w :=
      fun he => hw (he ▸ wordAtQuot_residue y i)
    simp [hn]

/-- Retain the native scalar, then draw a fresh quotient within that exact
residue class. The regenerated word has the full uniform XMD marginal. -/
theorem liftScalar_exact :
    ((residueOf <$> ($ᵗ FieldWord)) >>= liftScalar) =ᵈ ($ᵗ FieldWord) := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro w
  rw [prEvent_bind_eq_sum_fintype, Finset.sum_eq_single (residueOf w)]
  · rw [prEvent_map, SampleableType.prEvent_uniformSample, residueCount, liftScalar_mass,
      ite_eq_left rfl, SampleableType.prEvent_uniformSample_eq_singleton]
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
  · intro y _ hne
    rw [liftScalar_mass, ite_eq_right (Ne.symm hne), mul_zero]
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

/-- The native response and the reconstructed word have their original joint
law. In particular a public caller may recompute and compare the scalar. -/
theorem liftScalar_joint :
    ((residueOf <$> ($ᵗ FieldWord)) >>= fun y => (fun w => (y, w)) <$> liftScalar y) =ᵈ
      (fun w => (residueOf w, w)) <$> ($ᵗ FieldWord) := by
  refine EvalDistEq.trans ?_ (EvalDistEq.map liftScalar_exact (fun w => (residueOf w, w)))
  rw [map_bind]
  refine EvalDistEq.bind_congr_of_support _ (fun y _ => ?_)
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine EvalDistEq.bind_congr_of_support _ (fun w hw => ?_)
  simpa only [Function.comp_apply, liftScalar_residue y w hw] using (EvalDistEq.rfl (mx := (pure (y, w) : ProbComp _)))

/-- Supply precisely a 48-octet XMD target from a valid native scalar.
Values outside the BBS scalar range produce an explicit refusal. -/
noncomputable def targetFromScalar (n : Nat) : ProbComp (Option Word48) :=
  if h : n < bbsScalarOrder then (fun w => some (toFieldWord.symm w)) <$> liftScalar ⟨n, h⟩
  else pure none

theorem targetFromScalar_reduces (y : BbsResidue) (v : Option Word48)
    (hv : v ∈ support (targetFromScalar y.val)) :
    ∃ word, v = some word ∧ bbsScalarView (toFieldWord word) = y.val := by
  simp only [targetFromScalar, y.isLt, dite_true, support_map] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  refine ⟨toFieldWord.symm w, rfl, ?_⟩
  rw [Equiv.apply_symm_apply]
  exact congrArg Fin.val (liftScalar_residue y w hw)

end DeviceBinding.SharedShaXmd
