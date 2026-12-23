-- SPDX-License-Identifier: Apache-2.0
import Proofs.Composition.Views
import Proofs.Composition.Family

/-!
Condition on the public commitment parameters and the shared openings.
The comparison replaces both proof packages on this same tape. After
this replacement the remaining continuation takes just the public vector.
-/

namespace Proofs.Composition
open Spec Spec.Presentation OracleComp OracleSpec ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (a : Core F R U G Context L N)
    (f : Family F R U G Context L N P)

section
variable {X Y : Type}
theorem distanceAverage (p : ProbComp X) (k l : X → ProbComp Y)
    {δ : ℝ≥0∞} (bound : ∀ x ∈ support p, distance (k x) (l x) ≤ δ) :
    distance (p >>= k) (p >>= l) ≤ δ := by
  let : MeasurableSpace X := ⊤
  let : MeasurableSpace Y := ⊤
  have H := measureETVDist_bind_bind_le_lintegral p k l
    Measurable.of_discrete Measurable.of_discrete (fun _ => δ)
    (ae_evalDist_of_forall_mem_support p bound)
  change measureETVDist (p >>= k) (p >>= l) ≤ δ
  simpa using H

theorem sameProduct {n : ℕ} {Y : Fin n → Type}
    (p q : ∀ i, ProbComp (Y i)) (same : ∀ i, p i =ᵈ q i) :
    samples p =ᵈ samples q := by
  induction n with
  | zero => rw [Products.nil,Products.nil]
  | succ n ih =>
    rw [Products.cons,Products.cons]
    exact EvalDistEq.bind (same 0) fun a =>
      (ih (Y := fun i => Y i.succ) (fun i => p i.succ) (fun i => q i.succ)
        (fun i => same i.succ)).map (Fin.cons (α := Y) a)
end

variable (dummy : F)

theorem commitmentLaw (hide : c.PublicHiding)
    (x : Request f) (w : Witness a f) (u : U) (hu : u ∈ support c.setup) :
    values c a f x w u <$> samples (n := N) (fun _ => c.coins u) =ᵈ
      samples (n := N) (fun _ => c.apply u dummy <$> c.coins u) := by
  unfold values
  rw [Products.product_map]
  refine sameProduct _ _ fun i => ?_
  exact Products.supported_law c.setup
    (fun t => c.apply t (w.1 (x.committed i)) <$> c.coins t)
    (fun t => c.apply t dummy <$> c.coins t)
    (hide _ _) u hu

theorem privacy {α β : ℝ≥0∞} (hide : c.PublicHiding)
    (core : (a.view c).PrivateOn c.setup α)
    (family : (f.view c).PrivateOn c.setup β) :
    (Presentation.view c a f dummy).Private (α + β) := by
  rintro ⟨⟩ ⟨x,pk⟩ w ok
  refine (Products.congr_dist (realLaw c a f dummy x pk w)
    (simulatedLaw c a f dummy x pk)).trans_le ?_
  refine distanceAverage _ _ _ fun u hu => ?_
  have step := (commitmentLaw c a f dummy hide x w u hu).bind_left
    (publicAt c a f x pk u)
  rw [bind_map_left] at step
  refine (Products.congr_dist EvalDistEq.rfl step.symm).trans_le ?_
  unfold realAt
  refine distanceAverage _ _ _ fun r _ => ?_
  have hw := validInputs c a f x pk w u ok r
  exact Products.distance_bind _ _ _ _ (core u hu _ _ hw.1)
    fun h => (Products.distance_map (publish a f u _ h) _ _).trans (family u hu _ _ hw.2)

end
end Proofs.Composition
