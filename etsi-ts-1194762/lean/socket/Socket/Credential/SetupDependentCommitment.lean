-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RefreshedOpenings
import Socket.Credential.ExpectedVisits

/-! # Commitments to values chosen after seeing the common parameters

The cost is the average, over those parameters, of the distance
for the values actually chosen there. Fixed-input bounds can be
used if each choice ranges over a covered menu. Distinct slots may
use the same source of visible randomness. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Session Session.Visible

variable {F R U G I : Type} {N : ℕ} (c : Commitment F R U G)

theorem averageFinite [Fintype I] (p : ProbComp U) (loss : U → I → ℝ≥0∞) :
    average p (fun u => ∑ i, loss u i) = ∑ i, average p (fun u => loss u i) := by
  simpa only [tsum_fintype] using average_sum p loss

def chosen (a : U → F) : ProbComp (U × G) :=
  exposed c.setup fun u => c.apply u (a u) <$> c.coins u

def jointly (a : U → Fin N → F) : ProbComp (U × (Fin N → G)) :=
  exposed c.setup fun u => c.vector u (a u) <$> c.tape N u

noncomputable def localCost (a b : U → F) (u : U) :=
  distance (c.apply u (a u) <$> c.coins u) (c.apply u (b u) <$> c.coins u)

theorem chosenCost (a b : U → F) :
    distance (chosen c a) (chosen c b) = average c.setup (localCost c a b) :=
  showWith_distance c.setup (fun u => c.apply u (a u) <$> c.coins u)
    (fun u => c.apply u (b u) <$> c.coins u)

theorem vectorCost (a b : U → Fin N → F) :
    distance (jointly c a) (jointly c b) ≤ ∑ j : Fin N,
      distance (chosen c (fun u => a u j)) (chosen c (fun u => b u j)) := by
  let D := fun u j => localCost c (fun x => a x j) (fun x => b x j) u
  have E := showWith_distance c.setup (fun u => c.vector u (a u) <$> c.tape N u)
    (fun u => c.vector u (b u) <$> c.tape N u)
  refine E.le.trans ?_
  simp only [chosenCost]
  rw [← averageFinite c.setup D]
  refine average_mono _ _ _ (fun u _ => ?_)
  unfold vector tape
  rw [product_map (fun j => c.apply u (a u j)),product_map (fun j => c.apply u (b u j))]
  exact packages_distance (Y := fun _ => G) _ _ _ (fun _ => le_rfl)

theorem menuCost [Fintype I] (a b : U → F) (xs ys : I → F)
    (cover : ∀ u ∈ support c.setup, ∃ i, a u = xs i ∧ b u = ys i) :
    distance (chosen c a) (chosen c b) ≤
      ∑ i, distance (single c (xs i)) (single c (ys i)) := by
  let D := fun u i => localCost c (fun _ => xs i) (fun _ => ys i) u
  have E (i : I) : distance (single c (xs i)) (single c (ys i)) =
      average c.setup (fun u => D u i) := chosenCost c (fun _ => xs i) (fun _ => ys i)
  simp only [chosenCost,E]
  rw [← averageFinite c.setup D]
  refine average_mono _ _ _ (fun u hu => ?_)
  obtain ⟨i,ha,hb⟩ := cover u hu
  refine le_trans ?_ (Finset.single_le_sum (f := D u) (fun _ _ => zero_le) (Finset.mem_univ i))
  simp only [D,localCost,ha,hb,le_refl]


theorem supportedCost (a b : U → F) (ε : ℝ≥0∞)
    (close : ∀ u ∈ support c.setup, localCost c a b u ≤ ε) :
    distance (chosen c a) (chosen c b) ≤ ε :=
  (chosenCost c a b).trans_le (average_le _ _ close)

/-- Charge each possible choice by the smaller of its selection
probability and its own fixed-input joint distance. -/
theorem clippedCost [Fintype I] [DecidableEq I] (xs ys : I → F) (sel : U → I) :
    distance (chosen c (xs ∘ sel)) (chosen c (ys ∘ sel)) ≤
      ∑ i, min (Pr{let u ← c.setup}[sel u = i])
        (distance (single c (xs i)) (single c (ys i))) := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSpace G := ⊤
  let D := fun u i => localCost c (fun _ => xs i) (fun _ => ys i) u
  let W := fun (u : U) i => if sel u = i then D u i else 0
  have E : localCost c (xs ∘ sel) (ys ∘ sel) = fun u => ∑ i, W u i := by
    funext u
    simp [W,D,localCost]
  rw [chosenCost,E,averageFinite]
  refine Finset.sum_le_sum (fun i _ => le_min ?_ ?_)
  · have H := prEvent_bind_eq_lintegral_of_discrete c.setup pure (fun u => sel u = i)
    rw [bind_pure] at H
    refine le_trans ?_ H.ge
    unfold Session.average
    refine lintegral_mono (fun u => ?_)
    by_cases h : sel u = i
    · have hD : D u i ≤ 1 := measureETVDist_le_one _ _
      simpa [W,h] using hD
    · simp [W,h]
  · refine le_trans ?_ (chosenCost c (fun _ => xs i) (fun _ => ys i)).ge
    refine average_mono _ _ _ (fun u _ => ?_)
    change W u i ≤ D u i
    unfold W
    split
    · exact le_rfl
    · exact zero_le

end Socket.Credential.Disclosure.Abstract.Commitment
