-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.StatisticalSetup
import Socket.Credential.TypedVisibleCommitment

/-! # Statistical hiding for the direct typed presentation

The compared commitments include their public parameters. No
pointwise condition is imposed at a fixed public parameter. Only
vectors appearing in true fixed statements enter the criterion. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Hiding

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue
attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description) (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)

local notation "sys" => system d.c d.verify d.phi d.core d.plugins
local notation "inst" => links d.c d.verify d.phi d.core d.plugins
local notation "orig" => (attach d.c d.verify d.phi d.core d.plugins z w)
local notation "ok" => (d.task.relation () (z,pk) w)

noncomputable def fee : ℝ≥0∞ :=
  distance (d.c.shownVector (w.1 ∘ z.committed))
    (d.c.shownVector (fun _ : Fin d.N => d.dummy))

def Hides (η : ℝ≥0∞) : Prop :=
  ∀ (z : Stmt d) (pk : d.PK) (w : Visible.Witness d),
    d.task.relation () (z,pk) w → fee d z w ≤ η

theorem singleBound :
    fee d z w ≤ ∑ j : Fin d.N,
      distance (d.c.single (w.1 (z.committed j))) (d.c.single d.dummy) :=
  setupBound ((sys).request z) d.c orig.2 d.dummy

theorem lower :
    fee d z w ≤ distance (d.protocol.honest () (z,pk) w) (d.protocol.fake () (z,pk)) := by
  unfold Description.protocol
  rw [honest_eq,simulated_eq]
  exact Composite.setupLower sys d.c inst d.dummy z pk orig.2

theorem upper (valid : ok)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    distance (d.protocol.honest () (z,pk) w) (d.protocol.fake () (z,pk)) ≤
      (∑ i, δ i) + fee d z w := by
  unfold Description.protocol
  rw [honest_eq,simulated_eq]
  exact Composite.setupUpper sys d.c inst d.dummy z pk orig.2 valid δ loc

theorem required (η : ℝ≥0∞) (priv : d.protocol.Private η) : Hides d η :=
  fun x key v h => (lower d x key v).trans (priv () (x,key) v h)

theorem enough (η : ℝ≥0∞) (hide : Hides d η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    d.protocol.Private ((∑ i, δ i) + η) := by
  rintro ⟨⟩ ⟨x,key⟩ v good
  exact (upper d x key v good δ loc).trans (add_le_add le_rfl (hide x key v good))


def HidesOne (η : ℝ≥0∞) : Prop :=
  ∀ (z : Stmt d) (pk : d.PK) (w : Visible.Witness d),
    d.task.relation () (z,pk) w → ∀ j,
      distance (d.c.single (w.1 (z.committed j))) (d.c.single d.dummy) ≤ η

theorem requiredOne (η : ℝ≥0∞) (priv : d.protocol.Private η) : HidesOne d η :=
  fun x key v h j => Visible.necessary d x key v j η priv h

theorem liftOne (η : ℝ≥0∞) (each : HidesOne d η) :
    Hides d ((d.N : ℝ≥0∞) * η) := by
  intro x key v valid
  refine (singleBound d x v).trans ?_
  have H := Finset.sum_le_sum (s := Finset.univ) (fun j _ => each x key v valid j)
  simpa using H

theorem exact_local (η : ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private 0) :
    d.protocol.Private η ↔ Hides d η := by
  refine ⟨required d η,fun hide => ?_⟩
  have H := enough d η hide (fun _ => 0) loc
  rwa [Finset.sum_const_zero,zero_add] at H

namespace Series
variable (f : ℕ → Description)
local notation "x" => (Family.args f)

def Vector : Prop := ∃ η, negligible η ∧ ∀ n, Hides (f n) (η n)
def One : Prop := ∃ η, negligible η ∧ ∀ n, HidesOne (f n) (η n)

theorem one (priv : Family.Statistical f) : One f := by
  obtain ⟨η,s,h⟩ := priv
  exact ⟨η,s,fun n => requiredOne (f n) (η n) (h n)⟩

theorem liftOneSlot (width : Cslib.PolynomiallyBounded fun n => (f n).N)
    (hide : One f) : Vector f := by
  obtain ⟨η,s,h⟩ := hide
  exact ⟨_,s.polynomiallyBounded_mul width,fun n => liftOne (f n) (η n) (h n)⟩

/-- With polynomially many roles, the local errors can be
statistical. There is no exact-simulation hypothesis. -/
theorem vector_iff (poly : Cslib.PolynomiallyBounded fun n => (f n).P+1)
    (δ : Sequence.Rates x) (small : negligible (Sequence.mean x δ))
    (loc : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    Family.Statistical f ↔ Vector f := by
  constructor
  · rintro ⟨η,s,h⟩
    exact ⟨η,s,fun n => required (f n) (η n) (h n)⟩
  · rintro ⟨η,s,h⟩
    exact ⟨_,(Sequence.sum_small x poly δ small).add s,fun n =>
      enough (f n) (η n) (h n) (δ n) (loc n)⟩

/-- For polynomial width, hiding each admitted value at its own
visible position against the dummy is necessary and sufficient.
The same negligible bound has to work for every fixed true input
and position at a given security parameter. -/
theorem slot_iff (poly : Cslib.PolynomiallyBounded fun n => (f n).P+1)
    (width : Cslib.PolynomiallyBounded fun n => (f n).N)
    (δ : Sequence.Rates x) (small : negligible (Sequence.mean x δ))
    (loc : ∀ n i, ((x n).methods i).proof.Private (δ n i)) :
    Family.Statistical f ↔ One f :=
  ⟨one f,fun hide => (vector_iff f poly δ small loc).mpr (liftOneSlot f width hide)⟩

end Series

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Hiding
