-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MatrixAddition

/-! # An honest failure bound on supported preparations -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment

open Independent OracleComp OracleSpec ENNReal MeasureTheory
open Issue

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
attribute [local instance] Description.msgEq

open Exchange.Shared
variable (d : Description) (e : Extra d)
local notation "D" => (install d e)
variable (z : Stmt (install d e)) (pk : d.PK) (w : Visible.Witness (install d e))

def FailureOn (δ : ℝ≥0∞) : Prop :=
  ∀ u ∈ support d.c.setup, ∀ x a, (extraSystem d e).task.relation u x a →
    Pr{let b ← (extraSystem d e).proof.honest u x a}[
      ¬ (extraSystem d e).task.check u b.1 x b.2] ≤ δ

private theorem factor {U B : Type} (p : ProbComp U) (f : U → ProbComp B)
    (test pass : B → Prop) (δ : ℝ≥0∞)
    (bound : ∀ x ∈ support p, Pr{let t ← f x}[test t] ≤ Pr{let t ← f x}[pass t] * δ) :
    Pr{let t ← p >>= f}[test t] ≤ Pr{let t ← p >>= f}[pass t] * δ := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  by_cases hx : x ∈ support p
  · exact mul_le_mul' le_rfl (bound x hx)
  · have zero := not_not.mp (mt (mem_support_iff_prEvent_ne_zero p x).mpr hx)
    simp only [zero,zero_mul,le_refl]

theorem additional (ok : (D).task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : FailureOn d e δ) :
    Pr{let t ← (D).protocol.honest () (z,pk) w}[
      ¬ extraPass d e z t ∧ keptPass d e z pk t] ≤
      (1 - Reliability.whole d (prior d e z) pk (before d e w)) * δ := by
  rw [Reliability.whole,← (projection d e z pk w).prEvent_eq,prEvent_map,
      ← prEvent_not_eq_one_sub]
  simp only [not_not]
  rw [(real_law d e z pk w).prEvent_eq,(real_law d e z pk w).prEvent_eq]
  refine factor _ _ _ _ δ fun t ht => ?_
  have hu : t.1 ∈ support d.c.setup := by
    simp only [start,mem_support_bind_iff,mem_support_pure_iff] at ht
    obtain ⟨u,hu,r,_,a,_,b,_,h⟩ := ht
    subst t
    exact hu
  let v := showOld d e z w t
  let j : Fin (d.P+1) := 0
  have H := safe t.1 hu (predicateInput z j v.2.1)
    (evidence D z w.1 w.2.2 t.2.1 j) ⟨fun _ => rfl, ok.2.2 j⟩
  erw [real,prEvent_map,prEvent_map]
  unfold keptPass
  simp only [erase_insert]
  by_cases yes : d.task.check () v.1 (prior d e z,pk) v.2
  · simp only [v] at yes
    simp [yes]
    have Htrue {X : Type} (p : ProbComp X) : Pr{let _ ← p}[True] = 1 := by
      rw [← not_false_eq_true,prEvent_not_eq_one_sub,prEvent_false,tsub_zero]
    erw [Htrue,one_mul]
    exact H
  · simp only [v] at yes
    simp [yes]
    erw [prEvent_false]
    exact zero_le

private theorem affine (a δ : ℝ≥0∞) (ha : a ≤ 1) (hδ : δ ≤ 1) :
    a + (1 - a) * δ = a * (1 - δ) + δ := by
  have E : a * (1 - δ) + a * δ = a := by rw [← mul_add,tsub_add_cancel_of_le hδ,mul_one]
  have H : a * δ + (1 - a) * δ = δ := by rw [← add_mul,add_tsub_cancel_of_le ha,one_mul]
  exact (congrArg (fun x => x + (1 - a) * δ) E.symm).trans
    ((add_assoc _ _ _).trans (congrArg (fun x => a * (1 - δ) + x) H))

theorem conditionalAt (ok : (D).task.relation () (z,pk) w)
    (F δ : ℝ≥0∞) (old : Reliability.whole d (prior d e z) pk (before d e w) ≤ F)
    (safe : FailureOn d e δ) (hf : F ≤ 1) (hd : δ ≤ 1) :
    Reliability.whole D z pk w ≤ F + (1-F) * δ := by
  rw [rejection_split]
  refine (add_le_add le_rfl (additional d e z pk w ok δ safe)).trans ?_
  rw [affine _ _ (old.trans hf) hd,affine _ _ hf hd]
  exact add_le_add (mul_le_mul' old le_rfl) le_rfl

theorem conditional (F δ : ℝ≥0∞) (old : d.protocol.Failure F)
    (safe : FailureOn d e δ) (hf : F ≤ 1) (hd : δ ≤ 1) :
    (D).protocol.Failure (F + (1-F) * δ) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  exact conditionalAt d e x key y ok F δ (old () _ _ (prior_valid d e x key y ok)) safe hf hd

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Increment
