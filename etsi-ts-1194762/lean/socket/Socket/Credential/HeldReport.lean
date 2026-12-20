-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.IndependentProduct
import Socket.Credential.SessionOracle
import Socket.Credential.AverageVariation

/-! # Adaptive privacy from whole reports at a fixed credential

The comparison may come from any one-call argument. Only requests and
caches reached by the real holder incur costs. An observer can read the
shared cache before choosing each request. Failed calls remain in the
history and the returned cache is the state for the next round.
-/

namespace Socket.Credential.Session.Held
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory

variable {Q H R S Y G U : Type}

private theorem mean_pure {X : Type} (x : X) (f : X → ℝ≥0∞) :
    Session.average (pure x) f = f x := by
  let : MeasurableSpace X := ⊤
  simp [Session.average]

private theorem mean_plus {X : Type} (draw : ProbComp X) (a : ℝ≥0∞) (f : X → ℝ≥0∞) :
    Session.average draw (fun x => a + f x) = a + Session.average draw f := by
  let : MeasurableSpace X := ⊤
  unfold Session.average
  rw [lintegral_add_left Measurable.of_discrete]
  simp

noncomputable def ledger (price : Q → Cache H R → ℝ≥0∞) (z : History S (Cache H R) Q Y) :=
  (z.1.map (fun row => price row.1.1 row.1.2.2)).sum

theorem ledger_mean (call : Kernel Q (Cache H R) Y)
    (steps : List (Step S (Cache H R) Q Y)) (s : S) (σ : Cache H R)
    (price : Q → Cache H R → ℝ≥0∞) :
    Session.average (run call steps s σ) (ledger price) = expected call price steps s σ := by
  induction steps generalizing s σ with
  | nil => simp [run,expected,mean_pure,ledger]
  | cons step steps ih =>
    rw [run,expected,underBind]
    refine congrArg (Session.average _) ?_
    funext q
    rw [underBind,← mean_plus]
    refine congrArg (Session.average _) ?_
    funext y
    rw [underBind,← ih,← mean_plus]
    refine congrArg (Session.average _) ?_
    funext tail
    rw [mean_pure]
    simp only [ledger,List.map_cons,List.sum_cons]


variable [DecidableEq H] [SampleableType R]
    (real : G → U → Kernel Q (Cache H R) Y)
    (ideal : G → Kernel Q (Cache H R) Y)
    (rounds : G → List (Round S H R Q Y)) (s : G → S) (σ : G → Cache H R)

abbrev Transcript (G S H R Q Y : Type) := G × History S (Cache H R) Q Y

/-- Draw setup and credential once. Only the public part of the draw is exported. -/
noncomputable def presented (setup : ProbComp (G × U)) :
    ProbComp (Transcript G S H R Q Y) := do
  let (g,u) ← setup
  Prod.mk g <$> run (real g u) ((rounds g).map Round.step) (s g) (σ g)

noncomputable def simulated (draw : ProbComp G) :
    ProbComp (Transcript G S H R Q Y) := do
  let g ← draw
  Prod.mk g <$> run (ideal g) ((rounds g).map Round.step) (s g) (σ g)

noncomputable def cost (price : G → Q → Cache H R → ℝ≥0∞)
    (z : Transcript G S H R Q Y) := ledger (price z.1) z.2

/-- A fixed public simulation rule works for every supported private
draw with that public marginal and the stated on-path guarantee. -/
theorem history (draw : ProbComp G) (price : G → Q → Cache H R → ℝ≥0∞)
    (eligible : G → U → Q → Cache H R → Prop) :
    ∀ setup : ProbComp (G × U), (Prod.fst <$> setup) =ᵈ draw →
      (∀ a ∈ support setup, ∀ q t, eligible a.1 a.2 q t →
        tv (real a.1 a.2 q t) (ideal a.1 q t) ≤ price a.1 q t) →
      (∀ a ∈ support setup, OnPath (real a.1 a.2) (eligible a.1 a.2)
        ((rounds a.1).map Round.step) (s a.1) (σ a.1)) →
      tv (presented real rounds s σ setup) (simulated ideal rounds s σ draw) ≤
        Session.average (presented real rounds s σ setup) (cost price) := by
  intro setup marginal bound path
  let : MeasurableSpace (Transcript G S H R Q Y) := ⊤
  have law : simulated ideal rounds s σ draw =ᵈ
      simulated ideal rounds s σ (Prod.fst <$> setup) :=
    marginal.symm.bind fun _ => EvalDistEq.rfl
  rw [tv,measureETVDist_comm,measureETVDist_congr law EvalDistEq.rfl]
  simp only [presented,simulated,bind_map_left,underBind,underMap]
  refine (weighted setup setup _ _ _ ?_).trans_eq (by rw [same,zero_add])
  rintro ⟨g,u⟩ h
  refine (Independent.distance_map (Prod.mk g) _ _).trans ?_
  change tv _ _ ≤ Session.average _ (ledger (price g))
  rw [ledger_mean]
  refine (adaptive _ _ _ _ _).trans (charge_expected _ _ _ _ ?_ _ _ _ (path _ h))
  intro q t ok
  let : MeasurableSpace (Y × Cache H R) := ⊤
  rw [tv,measureETVDist_comm]
  exact bound (g,u) h q t ok

end Socket.Credential.Session.Held
