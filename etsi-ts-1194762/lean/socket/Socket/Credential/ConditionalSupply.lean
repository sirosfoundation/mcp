-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ConditionalBits
import Socket.Credential.KnowledgeBitAppend

/-! # Generating a prover state with one simulation per proof game

Split the prover bits into independent blocks. Generate the other
public parameters, insert the challenged coordinate, then simulate
one signing interaction at these parameters. The charge for other
public inputs is their sampling error. No inverse of their sampler
is used. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional.Given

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

open Individual.BitTape (Bits)

variable (i : Fin (P+1))
local notation "Env" => U × Others S i
variable (q : ProbComp (S i))

def stage (ρ : ProbComp (U × Others S i)) : ProbComp (U × Parameters S × T) := do
  let s ← q
  let z ← ρ
  let t ← μ (z.1,insertAt i z.2 s)
  pure (z.1,insertAt i z.2 s,t)

theorem staged (ind : ∀ u, k.params u i =ᵈ q) :
    start (k := k) c μ =ᵈ stage μ i q (Independent.auxiliary c.setup k.params i) := by
  let aux := Independent.auxiliary c.setup k.params i
  let post := fun h : U × Parameters S => do
    let t ← μ h
    pure (h.1,h.2,t)
  have H := (Independent.restore c.setup k.params i).symm.bind_left post
  simp only [start,post,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H ⊢
  refine H.trans ?_
  let f := fun (z : Env) (s : S i) => post (z.1,insertAt i z.2 s)
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap aux q f)
  refine EvalDistEq.bind_right aux fun z => ?_
  exact (ind z.1).bind_left (f z)

variable {n l : ℕ} (g : Bits n → U × Others S i)
    (w : U × Parameters S → Bits l → T)

def supply : Supply U T S i where
  length := n + l
  generate s a :=
    let y := Individual.BitTape.divide n l a
    let z := g y.1
    (z.1,z.2,w (z.1,insertAt i z.2 s) y.2)

def distribution (h : U × Parameters S) := w h <$> ($ᵗ Bits l : ProbComp _)

theorem supplied :
    model i (supply i g w) q =ᵈ
      stage (distribution w) i q (g <$> ($ᵗ Bits n)) := by
  refine EvalDistEq.bind_right q fun s => ?_
  let out := fun a : Bits n × Bits l =>
    let z := g a.1
    let h := insertAt i z.2 s
    (z.1,h,w (z.1,h) a.2)
  have H := (Individual.BitTape.independent n l).map out
  simp only [distribution,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H ⊢
  exact H

theorem cost (ind : ∀ u, k.params u i =ᵈ q) :
    fee (k := k) c (distribution w) i (supply i g w) q ≤
      distance (Independent.auxiliary c.setup k.params i) (g <$> ($ᵗ Bits n)) := by
  let : MeasurableSpace (U × Parameters S × T) := ⊤
  refine (measureETVDist_congr (staged c (distribution w) i q ind)
    (supplied i q g w)).trans_le ?_
  let proc := fun (s : S i) (z : Env) => do
    let t ← distribution w (z.1,insertAt i z.2 s)
    pure (z.1,insertAt i z.2 s,t)
  have H := distance_bind q q
    (fun s => Independent.auxiliary c.setup k.params i >>= proc s)
    (fun s => (g <$> ($ᵗ Bits n)) >>= proc s)
    (le_of_eq (distance_self _)) (fun s => Session.postprocess _ _ (proc s))
  rwa [zero_add] at H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional.Given
