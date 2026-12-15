-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SetupDependentCommitment
import Socket.Credential.AverageVariation

/-! # A randomized choice of public representatives after setup

The choices may be correlated across positions. Conditional on the
chosen vector and parameters the commitment coins are fresh. One
bound charges correlation for the whole vector once. Another uses
only the separate joint laws of each choice and the parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment.Lottery

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Session Session.Visible

variable {F R U G : Type} {N : ℕ} (c : Commitment F R U G)
    (a : Fin N → F) (pick : U → ProbComp (Fin N → F))

def reveal (z : U × (Fin N → F)) (b : Fin N → F) : ProbComp (U × (Fin N → G)) :=
  Prod.mk z.1 <$> (c.vector z.1 b <$> c.tape N z.1)

def sample := exposed c.setup fun u => do
  let b ← pick u
  c.vector u b <$> c.tape N u

theorem constant :
    (exposed c.setup pick >>= fun z => reveal c z a) =ᵈ c.shownVector a := by
  simp only [exposed,shownVector,bind_assoc,bind_map_left,reveal]
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

theorem withDraw :
    (exposed c.setup pick >>= fun z => reveal c z z.2) = sample c pick := by
  simp only [sample,exposed,bind_assoc,bind_map_left,reveal,map_bind]

def atSlot (j : Fin N) (z : U × (Fin N → F)) : U × F := (z.1,z.2 j)

noncomputable def cost (x : F) (z : U × F) :=
  localCost c (fun _ => x) (fun _ => z.2) z.1

theorem commonCost :
    distance (c.shownVector a) (sample c pick) ≤ ∑ j : Fin N,
      average (atSlot j <$> exposed c.setup pick) (cost c (a j)) := by
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  rw [← withDraw]
  refine (measureETVDist_congr (constant c a pick).symm (EvalDistEq.refl _)).trans_le ?_
  simp only [underMap]
  let q := exposed c.setup pick
  let w := fun z j => cost c (a j) (atSlot j z)
  rw [← averageFinite q w]
  have E := weighted q q (fun z => reveal c z a) (fun z => reveal c z z.2)
    (fun z => ∑ j, w z j) (by
      intro z _
      refine (distance_map (Prod.mk z.1) _ _).trans ?_
      unfold vector tape
      rw [product_map (fun j => c.apply z.1 (a j)),product_map (fun j => c.apply z.1 (z.2 j))]
      exact packages_distance (Y := fun _ => G) _ _ _ (fun _ => le_rfl))
  rw [same,zero_add] at E
  exact E

noncomputable def perSlot (j : Fin N) (ref : ProbComp F) :=
  distance (atSlot j <$> exposed c.setup pick) (exposed c.setup (fun _ => ref))

theorem individualCost (j : Fin N) (ref : ProbComp F) (η : ℝ≥0∞)
    (hide : ∀ b ∈ support ref, distance (c.single (a j)) (c.single b) ≤ η) :
    average (atSlot j <$> exposed c.setup pick) (cost c (a j)) ≤ η + perSlot c pick j ref := by
  let : MeasurableSpace G := ⊤
  refine (averageVariation _ (exposed c.setup (fun _ => ref)) (cost c (a j))
    (fun _ => measureETVDist_le_one _ _)).trans (add_le_add ?_ le_rfl)
  simp only [exposed,underBind,underMap]
  rw [underSwap c.setup ref (fun u b => cost c (a j) (u,b))]
  refine average_le _ _ (fun b hb => ?_)
  exact (chosenCost c (fun _ => a j) (fun _ => b)).ge.trans (hide b hb)

theorem resample (ref : ProbComp (Fin N → F)) :
    distance (sample c (fun _ => ref)) (sample c pick) ≤
      distance (exposed c.setup pick) (exposed c.setup (fun _ => ref)) := by
  let : MeasurableSpace (U × (Fin N → F)) := ⊤
  rw [← withDraw,← withDraw]
  refine (postprocess _ _ (fun z => reveal c z z.2)).trans_eq (measureETVDist_comm _ _)

theorem allAtOnce (ref : ProbComp (Fin N → F)) (η : Fin N → ℝ≥0∞)
    (hide : ∀ b ∈ support ref, ∀ j,
      distance (c.single (a j)) (c.single (b j)) ≤ η j) :
    distance (c.shownVector a) (sample c pick) ≤ (∑ j, η j) +
      distance (exposed c.setup pick) (exposed c.setup (fun _ => ref)) := by
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  refine (measureETVDist_triangle _ (sample c (fun _ => ref)) _).trans
    (add_le_add ((commonCost c a _).trans ?_) (resample c pick ref))
  refine Finset.sum_le_sum (fun j _ => ?_)
  simp only [underMap,exposed,underBind,atSlot]
  rw [underSwap c.setup ref (fun u b => cost c (a j) (u,b j))]
  exact average_le _ _ fun b hb =>
    (chosenCost c (fun _ => a j) (fun _ => b j)).ge.trans (hide b hb j)

theorem combine (ref : ProbComp (Fin N → F)) (marg : Fin N → ProbComp F) (η : Fin N → ℝ≥0∞)
    (hide : ∀ b ∈ support ref, ∀ j, distance (c.single (a j)) (c.single (b j)) ≤ η j)
    (each : ∀ j, ∀ b ∈ support (marg j), distance (c.single (a j)) (c.single b) ≤ η j) :
    distance (c.shownVector a) (sample c pick) ≤ (∑ j, η j) +
      min (distance (exposed c.setup pick) (exposed c.setup (fun _ => ref)))
        (∑ j, perSlot c pick j (marg j)) := by
  rw [← min_add_add_left]
  refine le_min (allAtOnce c a pick ref η hide) ((commonCost c a pick).trans ?_)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => individualCost c a pick j _ _ (each j)

end Socket.Credential.Disclosure.Abstract.Commitment.Lottery
