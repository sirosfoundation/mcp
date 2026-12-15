-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SelectedStatement

/-! # Transferring local knowledge for chosen statements

The local game samples a single public parameter and allows its reader
to inspect the tape of the projected prover. The proof compares the
entire statement and the actual local output. Reconstruction is paid
once before the union bound. -/

namespace Socket.Credential.Disclosure.Abstract.Selected

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T
local notation "Draw" => Parameters S × Parameters Z
variable (e : Readers m T)

def project (i : Fin (P+1)) (z : Actual m b) : Projected m b i := ⟨z.1,z.2 i⟩

def atChallenge (i : Fin (P+1)) (u : U) (x : Draw) : ProbComp (Projected m b i) := do
  let t ← b.coins
  let z := (u,x.1,t)
  let w ← e i u (x.1 i) x.2 t (sent b z).index
  pure ⟨z,w⟩

theorem marked_eq (i : Fin (P+1)) :
    (do let u ← c.setup
        k.marked u i >>= atChallenge m b e i u) = challenged m c b i (e i) := by
  simp only [challenged,Ceremony.marked,atChallenge,bind_assoc,pure_bind,Ceremony.given]

theorem evaluate_projection (i : Fin (P+1)) (u : U) (x : Draw) :
    project m b i <$> evaluate m b e u x =ᵈ
      (k.replace i x >>= atChallenge m b e i u) := by
  have E : project m b i <$> evaluate m b e u x =ᵈ
      (do let t ← b.coins
          let z := (u,x.1,t)
          let w ← read m b e z x.2 i
          pure (⟨z,w⟩ : Projected m b i)) := by
    rw [evaluate,map_bind]
    refine EvalDistEq.bind_right _ fun t => ?_
    let z := (u,x.1,t)
    let pair := Sigma.mk (β := fun a : Base => Option (Evidence (active m b a) R i)) z
    have H := (packages_marginal (read m b e z x.2) i).map pair
    rw [Functor.map_map] at H
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at H ⊢
    exact H
  refine E.trans ?_
  simp only [read,Ceremony.replace,atChallenge,bind_assoc,pure_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap b.coins (k.draw i) (fun t a => do
    let z := (u,x.1,t)
    let w ← e i u (x.1 i) (Function.update x.2 i a) t (sent b z).index
    pure (⟨z,w⟩ : Projected m b i)))
  refine EvalDistEq.bind_right _ fun t => ?_
  unfold active
  rw [bind_assoc]
  exact EvalDistEq.rfl

theorem exact_challenge (i : Fin (P+1)) :
    project m b i <$> auxiliary m c b e =ᵈ challenged m c b i (e i) := by
  rw [← marked_eq m c b e i,auxiliary,map_bind]
  refine EvalDistEq.bind_right _ fun u => ?_
  refine EvalDistEq.trans ?_ ((k.one_challenge u i).bind_left (atChallenge m b e i u))
  rw [map_bind,bind_assoc]
  exact EvalDistEq.bind_right _ (evaluate_projection m b e i u)

def anyMiss (z : Actual m b) := ∃ i, missed m c b i (project m b i z)

theorem errors :
    Pr{let z ← joint m c b e}[anyMiss m c b z] ≤
      (∑ i, localError m c b i (e i)) + k.fee c.setup := by
  let : MeasurableSpace (Actual m b) := ⊤
  have D := measure_absDiff_apply_le_measureETVDist (joint m c b e) (auxiliary m c b e)
    (s := {z | anyMiss m c b z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ (anyMiss m c b),
      ← prEvent_eq_evalDist_of_discrete _ (anyMiss m c b)] at D
  refine (ENNReal.absDiff_le_iff.mp D).1.trans (add_le_add ?_ (simulation_distance m c b e))
  unfold anyMiss
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [localError,← (exact_challenge m c b e i).prEvent_eq,prEvent_map]

end Socket.Credential.Disclosure.Abstract.Selected
