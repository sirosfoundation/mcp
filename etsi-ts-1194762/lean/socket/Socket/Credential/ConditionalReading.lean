-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AuxiliaryKnowledge

/-! # Reading the witnesses with a setup-dependent prover state

The state is sampled after all the public parameters. Its kernel
can, for example, execute an adaptive issuer interaction. Every
local reader sees the same realized state. The binding reduction
generates a single such state, then compares the actual openings. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
    {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)
    (μ : U × Parameters S → ProbComp T)

local notation "Base" => U × Parameters S × T

def start : ProbComp (U × Parameters S × T) := do
  let u ← c.setup
  let h ← packages (k.params u)
  let t ← μ (u,h)
  pure (u,h,t)

variable (e : Family m b)

def actual : ProbComp (Actual m b) := do
  let x ← start (k := k) c μ
  Sigma.mk x <$> packages (fun i => e i x)

def localRun (i : Fin (P+1)) (l : ReadAt m b i) : ProbComp (Projected m b i) := do
  let x ← start (k := k) c μ
  Sigma.mk x <$> l x

theorem projection (i : Fin (P+1)) :
    project m b i <$> actual m c b μ e =ᵈ localRun m c b μ i (e i) := by
  rw [actual,localRun,map_bind]
  refine EvalDistEq.bind_right _ fun x => ?_
  have h := (packages_marginal (fun j => e j x) i).map
    (Sigma.mk (β := fun z : Base => Option (Evidence (active m b z) R i)) x)
  rw [Functor.map_map] at h ⊢
  exact h

variable [DecidableEq F]

def binding (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let h ← packages (k.params u)
  let t ← μ (u,h)
  let x := (u,h,t)
  compareOpenings (active m b x) <$> packages (fun i => e i x)

theorem binding_eq :
    (fun z => (z.1.1, report m b z)) <$> actual m c b μ e =
      Session.Visible.showWith c.setup (binding m b μ e) := by
  simp only [Session.Visible.showWith,binding,actual,start,bind_assoc,pure_bind,map_bind,
    Functor.map_map]
  rfl

theorem aggregate (loss : Fin (P+1) → ℝ≥0∞)
    (bounds : ∀ i, Pr{let z ← localRun m c b μ i (e i)}[missed m c b i z] ≤ loss i) :
    Pr{let z ← actual m c b μ e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
      (∑ i, loss i) +
        Pr{let z ← Session.Visible.showWith c.setup (binding m b μ e)}[Win c z.1 z.2] := by
  rw [← binding_eq m c b μ e,prEvent_map]
  refine (prEvent_mono _ _ _ (fun z h => cover m c b z h.1 h.2)).trans
    ((prEvent_or_le _ (anyMiss m c b) _).trans (add_le_add ?_ le_rfl))
  unfold anyMiss
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have H := bounds i
  rw [← (projection m c b μ e i).prEvent_eq,prEvent_map] at H
  exact H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional
