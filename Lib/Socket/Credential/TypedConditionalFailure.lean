-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedRetainedRejection

/-! # Rejection conditional on common parameters and openings

Fix the common draws before using the independent local draws. No
independence is asserted of the two unconditional rejection events. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue

private theorem averageFactor {A B : Type} (p : ProbComp A) (f : A → ProbComp B)
    (test pass : B → Prop) (δ : ℝ≥0∞)
    (bound : ∀ x, Pr{let t ← f x}[test t] ≤ Pr{let t ← f x}[pass t] * δ) :
    Pr{let t ← p >>= f}[test t] ≤ Pr{let t ← p >>= f}[pass t] * δ := by
  rw [prEvent_bind_eq_tsum,prEvent_bind_eq_tsum,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun x => ?_
  rw [mul_assoc]
  exact mul_le_mul' le_rfl (bound x)

variable (d : Description) (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)
local notation "CD" => coreSystem d.c d.verify d.core

private theorem fixedInputs (ok : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Failure δ) (u : d.U) (r : Tape d) :
    let both := Restore.both d u (commitments d z w.1 u r)
      (Restore.orig d z pk w u r) (Restore.rest d z w u r)
    Pr{let t ← both}[coreRejected d z pk t ∧ ¬ rejected d z (view d t)] ≤
      Pr{let t ← both}[¬ rejected d z (view d t)] * δ := by
  let v := commitments d z w.1 u r
  let a := Restore.orig d z pk w u r
  let b := Restore.rest d z w u r
  have swap : Restore.both d u v a b =ᵈ
      (do let s ← b; (fun c => Restore.joinAll d u v c s) <$> a) := by
    simp only [Restore.both,map_eq_bind_pure_comp]
    exact EvalDistEq.bind_bind_swap _ _ _
  dsimp only
  rw [swap.prEvent_eq,swap.prEvent_eq]
  refine averageFactor _ _ _ _ δ fun s => ?_
  rw [prEvent_map,prEvent_map]
  have keep (c : Restore.CorePair d) :
      view d (Restore.joinAll d u v c s) = (u,v,s) := by
    have H : (fun j : Fin d.P =>
        Fin.cons (α := Pack (Slots d.S₀ d.S) (Slots d.Y₀ d.Y)) c s j.succ) = s :=
      funext fun j => Fin.cons_succ (α := Pack (Slots d.S₀ d.S) (Slots d.Y₀ d.Y)) c s j
    exact congrArg (fun t => (u,v,t)) H
  have core (c : Restore.CorePair d) :
      coreRejected d z pk (Restore.joinAll d u v c s) =
        (¬ d.core.check u c.1 (coreInput z pk v) c.2) := by
    have H : Fin.cons (α := Pack (Slots d.S₀ d.S) (Slots d.Y₀ d.Y)) c s 0 = c :=
      Fin.cons_zero _ _
    simp only [coreRejected,Restore.joinAll,Composite.publish,H]
  by_cases h : rejected d z (u,v,s)
  · simp [keep,h]
  · have H := safe u (coreInput z pk v) (w.1,w.2.1,r)
      ⟨ok.1,ok.2.1,fun _ => rfl⟩
    simp [keep,core,h]
    exact H

/-- Integrate the conditional bound over exactly the honest opening tape
and common setup. The product involves the probability of retained success. -/
theorem additional_le (ok : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Failure δ) :
    additional d z pk w ≤ (1 - retained d z w) * δ := by
  rw [additional,retained,← (baseLaw d z w.1 w.2.2 pk w.2.1).prEvent_eq,
    prEvent_map,← prEvent_not_eq_one_sub,(Restore.full d z pk w).prEvent_eq,
    (Restore.full d z pk w).prEvent_eq]
  refine averageFactor _ _ _ _ δ fun u => ?_
  exact averageFactor _ _ _ _ δ (fixedInputs d z pk w ok δ safe u)

private theorem rearrange (a δ : ℝ≥0∞) (ha : a ≤ 1) (hδ : δ ≤ 1) :
    a + (1 - a) * δ = a * (1 - δ) + δ := by
  have E : a * (1 - δ) + a * δ = a := by
    rw [← mul_add,tsub_add_cancel_of_le hδ,mul_one]
  have H : a * δ + (1 - a) * δ = δ := by
    rw [← add_mul,add_tsub_cancel_of_le ha,one_mul]
  exact (congrArg (· + (1 - a) * δ) E.symm).trans
    ((add_assoc _ _ _).trans (congrArg (a * (1 - δ) + ·) H))

/-- The extra charge applies only to retained success. It is the product
at each fixed common input that justifies this inequality. -/
theorem conditionalBound (ok : d.task.relation () (z,pk) w)
    (b δ : ℝ≥0∞) (bound : retained d z w ≤ b) (hb : b ≤ 1)
    (safe : (CD).proof.Failure δ) (hδ : δ ≤ 1) :
    whole d z pk w ≤ b + (1 - b) * δ := by
  rw [whole_split]
  refine (add_le_add le_rfl (additional_le d z pk w ok δ safe)).trans ?_
  rw [rearrange _ _ (bound.trans hb) hδ,rearrange _ _ hb hδ]
  exact add_le_add (mul_le_mul' bound le_rfl) le_rfl

variable (k : Core d)
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

/-- Uniform replacement bound with only a one-sided comparison of predicate
rejections. The old whole failure bound and the change are clipped at one. -/
theorem replaceConditional (F κ δ : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δ) (hδ : δ ≤ 1)
    (compare : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        retained new x y ≤ retained d x t + κ) :
    (new).protocol.Failure (min 1 (F + κ) + (1 - min 1 (F + κ)) * δ) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  obtain ⟨old,t,prior,shift⟩ := compare x key y ok
  have H : retained d x t ≤ F := (retained_le d x old t).trans (earlier () (x,old) t prior)
  exact conditionalBound new x key y ok _ δ
    (le_min (prEvent_le_one _) (shift.trans (add_le_add H le_rfl))) (min_le_left _ _) safe hδ

/-- Recover the simple additive bound under the same comparison. -/
theorem replaceAdditive (F κ δ : ℝ≥0∞)
    (earlier : d.protocol.Failure F) (safe : (headLaw).proof.Failure δ) (hδ : δ ≤ 1)
    (compare : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        retained new x y ≤ retained d x t + κ) :
    (new).protocol.Failure (F + κ + δ) := by
  intro u x y ok
  refine (replaceConditional d k F κ δ earlier safe hδ compare u x y ok).trans ?_
  refine add_le_add (min_le_right _ _) ?_
  exact (mul_le_mul' tsub_le_self le_rfl).trans (one_mul δ).le

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability
