-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPrivacyReuse

/-! # Reusing honest completeness after changing the credential

On the same typed statement, rejection by the retained predicates is
one event on the joint projection of the honest observation. The old
verifier rejects whenever this event occurs. In the new presentation
we add the probability of rejection by the replacement core. Every
probability includes the public setup and the original honest draws.
-/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)

local notation "CD" => coreSystem d.c d.verify d.core

def rejected (t : Projection d) : Prop :=
  ¬ ∀ j, (d.plugins j).check t.1 (t.2.2 j).1 (predicateInput z j t.2.1) (t.2.2 j).2

noncomputable def retained :=
  Pr{let t ← law d z w.1 w.2.2}[rejected d z t]

noncomputable def whole :=
  Pr{let t ← d.protocol.honest () (z,pk) w}[¬ d.task.check () t.1 (z,pk) t.2]

/-- This comparison needs no assumption about the old core. -/
theorem retained_le : retained d z w ≤ whole d z pk w := by
  rw [retained,← (baseLaw d z w.1 w.2.2 pk w.2.1).prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ (fun _ bad good => bad good.2)

def coreRejected (t : Visible.Full d) : Prop :=
  ¬ d.core.check t.1.1 (t.1.2 0) (coreInput z pk t.2.1) (t.2.2 0)

/-- The local check sees the very commitments produced by the presenter
and uses its own sampled parameters. The other proofs are marginalized
without conditioning on any verification outcome. -/
theorem coreFailure (valid : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Failure δ) :
    Pr{let t ← d.protocol.honest () (z,pk) w}[coreRejected d z pk t] ≤ δ := by
  rw [(Restore.full d z pk w).prEvent_eq]
  refine Socket.prEvent_bind_le_of_support _ _ _ fun u _ => ?_
  refine Socket.prEvent_bind_le_of_support _ _ _ fun r _ => ?_
  let v := commitments d z w.1 u r
  let a := Restore.orig d z pk w u r
  let b := Restore.rest d z w u r
  let read : Visible.Full d → d.U × Vector d × Restore.CorePair d :=
    fun t => (t.1.1,t.2.1,t.1.2 0,t.2.2 0)
  have marginal : read <$> Restore.both d u v a b =ᵈ
      (fun p => (u,v,p)) <$> a := by
    have keep (p : Restore.CorePair d) (t : Restore.Predicates d) :
        read (Restore.joinAll d u v p t) = (u,v,p) := by
      have h : Fin.cons (α := Pack (Slots d.S₀ d.S) (Slots d.Y₀ d.Y)) p t 0 = p :=
        Fin.cons_zero _ _
      exact congrArg (fun q : Restore.CorePair d => (u,v,q)) h
    rw [Restore.both,map_bind]
    simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,keep]
    exact EvalDistEq.bind_right a fun p => EvalDistEq.bind_const b (pure (u,v,p))
  have E := marginal.prEvent_eq (fun x =>
    ¬ d.core.check x.1 x.2.2.1 (coreInput z pk x.2.1) x.2.2.2)
  rw [prEvent_map,prEvent_map] at E
  exact E.trans_le (safe u (coreInput z pk v) (w.1,w.2.1,r)
    ⟨valid.1,valid.2.1,fun _ => rfl⟩)

theorem whole_le (valid : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Failure δ) :
    whole d z pk w ≤ retained d z w + δ := by
  rw [retained,← (baseLaw d z w.1 w.2.2 pk w.2.1).prEvent_eq,prEvent_map]
  refine le_trans ?_ (add_le_add le_rfl (coreFailure d z pk w valid δ safe))
  refine (prEvent_mono _ _ _ ?_).trans (prEvent_or_le _ _ _)
  intro t bad
  by_cases h : rejected d z (view d t)
  · exact Or.inl h
  · exact Or.inr fun pass => bad ⟨pass,not_not.mp h⟩

variable (k : Core d)
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

/-- Actual failure of one new input, compared with any old input at the
same request. The distance is on the honest joint predicate view alone. -/
theorem inheritAt (key : k.PK) (y : Visible.Witness new)
    (valid : (new).task.relation () (z,key) y)
    (δ : ℝ≥0∞) (safe : (headLaw).proof.Failure δ) :
    whole new z key y ≤ whole d z pk w + δ +
      distance (law d z y.1 y.2.2) (law d z w.1 w.2.2) := by
  let : MeasurableSpace (Projection d) := ⊤
  rw [add_right_comm]
  refine (whole_le new z key y valid δ safe).trans (add_le_add ?_ le_rfl)
  exact (prEvent_le_prEvent_add_measureETVDist
    (law d z y.1 y.2.2) (law d z w.1 w.2.2) (rejected d z) Measurable.of_discrete).trans
      (add_le_add (retained_le d z pk w) le_rfl)

/-- One comparison witness per true new input suffices. No individual
predicate completeness hypothesis is used, even with overlapping inputs. -/
theorem inheritAll (ε δ μ : ℝ≥0∞)
    (earlier : d.protocol.Failure ε) (safe : (headLaw).proof.Failure δ)
    (compare : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        distance (law d x y.1 y.2.2) (law d x t.1 t.2.2) ≤ μ) :
    (new).protocol.Failure (ε + δ + μ) := by
  rintro ⟨⟩ ⟨x,key⟩ y ok
  obtain ⟨old,t,prior,cost⟩ := compare x key y ok
  exact (inheritAt d x old t k key y ok δ safe).trans
    (add_le_add (add_le_add (earlier () (x,old) t prior) le_rfl) cost)

/-- The coverage condition already used for privacy supplies the comparison
record, the same auxiliary witnesses, and exact equality of the joint laws. -/
theorem byCoverage (ε δ : ℝ≥0∞)
    (earlier : d.protocol.Failure ε) (safe : (headLaw).proof.Failure δ)
    (cover : Transfer.Covered d k) :
    (new).protocol.Failure (ε + δ) := by
  have H := inheritAll d k ε δ 0 earlier safe (by
    intro x key y ok
    obtain ⟨old,m,sig,auth,revealed,same⟩ := cover x key y ok
    refine ⟨old,(m,sig,y.2.2),Transfer.reusable d k x key y ok old m sig auth revealed same,?_⟩
    change distance (law d x y.1 y.2.2) (law d x m y.2.2) ≤ 0
    rw [Transfer.fixed d x m y.1 y.2.2 same,distance_self])
  simpa only [add_zero] using H

theorem complete_iff_zero {U S X Y W : Type} {f : Individual.Task U S X Y W}
    (l : SystemProof f) : l.Complete ↔ l.Failure 0 := by
  constructor
  · intro h u x v ok
    rw [prEvent_not_eq_one_sub,h u x v ok,tsub_self]
  · intro h u x v ok
    have E := h u x v ok
    rw [prEvent_not_eq_one_sub] at E
    exact le_antisymm (prEvent_le_one _) (tsub_eq_zero_iff_le.mp (le_antisymm E zero_le))

/-- Agreement in law suffices even when exact coordinate coverage is unavailable. -/
theorem perfect (earlier : d.protocol.Complete) (safe : (headLaw).proof.Complete)
    (compare : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old t, d.task.relation () (x,old) t ∧
        law d x y.1 y.2.2 =ᵈ law d x t.1 t.2.2) : (new).protocol.Complete := by
  apply (complete_iff_zero _).mpr
  have H := inheritAll d k 0 0 0 ((complete_iff_zero _).mp earlier)
    ((complete_iff_zero _).mp safe) (by
      intro x key y ok
      obtain ⟨old,t,prior,same⟩ := compare x key y ok
      let : MeasurableSpace (Projection d) := ⊤
      exact ⟨old,t,prior,((measureETVDist_eq_zero_iff _ _).mpr same.evalDist_eq).le⟩)
  simpa only [add_zero] using H

theorem perfectByCoverage (earlier : d.protocol.Complete) (safe : (headLaw).proof.Complete)
    (cover : Transfer.Covered d k) : (new).protocol.Complete := by
  apply (complete_iff_zero _).mpr
  simpa only [add_zero] using byCoverage d k 0 0
    ((complete_iff_zero _).mp earlier) ((complete_iff_zero _).mp safe) cover

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Reliability
