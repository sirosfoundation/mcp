-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedHistory
import Socket.Credential.AverageVariation

/-! # Charging the actual recorded history

Each charge uses the request and its pre-wallet cache in the real report.
The outer average includes failed attempts. Within one call the local
certificate may still average over simulated prefixes. Public setup can
include a sampled issuer key and the initial table. The holder is drawn
only once. The ideal law uses just the public marginal.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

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

noncomputable def ledger (price : Q → Cache H R → ℝ≥0∞) (z : Transcript S Q F A H R) :=
  (z.1.map (fun row => price row.1.1 row.1.2.2)).sum

theorem ledger_mean (call : Kernel Q (Cache H R) (Delivery F A H R))
    (steps : List (Step S (Cache H R) Q (Delivery F A H R))) (s : S) (σ : Cache H R)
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

theorem actual (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A) (rounds : List (Round S H R Q (Delivery F A H R)))
    (s : S) (σ : Cache H R) (price : Q → Cache H R → ℝ≥0∞)
    (path : OnPath (held p w u) (fun r t => Bill p w u b r t (price r t))
      (rounds.map Round.step) s σ) :
    tv (run (held p w u) (rounds.map Round.step) s σ)
       (run (sample p b) (rounds.map Round.step) s σ) ≤
      Session.average (run (held p w u) (rounds.map Round.step) s σ) (ledger price) := by
  rw [ledger_mean]
  exact expected_bound p w u b rounds s σ price path

variable {G : Type} (p : G → Plan Q F H R A) (w : G → Wallet Q U W F H R A)
    (b : G → Simulator Q F H R A) (rounds : G → List (Round S H R Q (Delivery F A H R)))
    (s : G → S) (σ : G → Cache H R)

noncomputable def presented (setup : ProbComp (G × U)) :
    ProbComp (G × Transcript S Q F A H R) := do
  let (g,u) ← setup
  Prod.mk g <$> run (held (p g) (w g) u) ((rounds g).map Round.step) (s g) (σ g)

noncomputable def simulated (publicDraw : ProbComp G) :
    ProbComp (G × Transcript S Q F A H R) := do
  let g ← publicDraw
  Prod.mk g <$> run (sample (p g) (b g)) ((rounds g).map Round.step) (s g) (σ g)

/-- The same simulator family and public setup sampler serve every
eligible distribution of held credentials with that public marginal.
The verifier schedule and the observer may depend on the public draw. -/
theorem public_ledger (publicDraw : ProbComp G) (price : G → Q → Cache H R → ℝ≥0∞) :
    ∀ setup : ProbComp (G × U), (Prod.fst <$> setup) =ᵈ publicDraw →
    (∀ a ∈ support setup,
      OnPath (held (p a.1) (w a.1) a.2)
        (fun r t => Bill (p a.1) (w a.1) a.2 (b a.1) r t (price a.1 r t))
        ((rounds a.1).map Round.step) (s a.1) (σ a.1)) →
    tv (presented p w rounds s σ setup) (simulated p b rounds s σ publicDraw) ≤
      Session.average (presented p w rounds s σ setup) (fun z => ledger (price z.1) z.2) := by
  intro setup marginal path
  let : MeasurableSpace (G × Transcript S Q F A H R) := ⊤
  have law : simulated p b rounds s σ publicDraw =ᵈ
      simulated p b rounds s σ (Prod.fst <$> setup) :=
    marginal.symm.bind fun _ => EvalDistEq.rfl
  rw [tv,measureETVDist_comm,measureETVDist_congr law EvalDistEq.rfl]
  simp only [presented,simulated,bind_map_left,underBind,underMap]
  refine (weighted setup setup _ _ _ ?_).trans_eq (by rw [same,zero_add])
  rintro ⟨g,u⟩ h
  refine (Independent.distance_map (Prod.mk g) _ _).trans ?_
  let : MeasurableSpace (Transcript S Q F A H R) := ⊤
  rw [Independent.distance,measureETVDist_comm]
  exact actual (p g) (w g) u (b g) (rounds g) (s g) (σ g) (price g) (path _ h)

end Socket.Credential.Ordered.Repeated
