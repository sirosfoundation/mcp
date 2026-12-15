-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PortableComposition

/-! # What remains of a joint view after forgetting the core

Share the public commitment parameters, the whole commitment vector
and the parameters and proof at every predicate port. The core-specific
parameters and proof are removed. Comparisons refer to this joint
projection on all runs, without conditioning on acceptance. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I PK' A' : Type} {L N P : ℕ}
    (q : I → Request F PK A Context L N P) (c : Commitment F R U G)
    (allowed : I → Context → Prop)

variable {S Y : Fin P → Type} {S₀ Y₀ : Type}

def portsOnly (z : U × Transcript N G (Slots S₀ S) (Slots Y₀ Y)) :
    U × (Fin N → G) × (∀ i, Pack S Y i) := (z.1,z.2.1,fun j => z.2.2 j.succ)

def visible (z : (U × Parameters (Slots S₀ S)) × (Fin N → G) × Parameters (Slots Y₀ Y)) :
    U × (Fin N → G) × (∀ i, Pack S Y i) :=
  (z.1.1,z.2.1,fun j => (z.1.2 j.succ,z.2.2 j.succ))

theorem ports_only (u : U) {T : Type}
    (params : (i : Fin (P+1)) → ProbComp (Slots S₀ S i))
    (tape : ProbComp T) (v : T → Fin N → G)
    (action : T → (i : Fin (P+1)) → Slots S₀ S i → ProbComp (Slots Y₀ Y i)) :
    (fun z => portsOnly (u,z)) <$> twoStage params tape v action =ᵈ
      (do let t ← tape
          (fun y => (u,v t,y)) <$> together (S := S) (Y := Y)
            (fun j => params j.succ) (fun j => action t j.succ)) := by
  refine ((twoStage_law params tape v action).map (fun z => portsOnly (u,z))).trans ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  let k := fun i => packet (params i) (action t i)
  let Z := Pack (Slots S₀ S) (Slots Y₀ Y)
  have tail (a : Z 0) (b : ∀ i : Fin P, Z i.succ) :
      portsOnly (S := S) (Y := Y) (u,v t,Fin.cons (α := Z) a b) = (u,v t,b) := by
    have H : (fun i : Fin P => Fin.cons (α := Z) a b i.succ) = b :=
      funext fun i => Fin.cons_succ a b i
    exact congrArg (fun z => (u,v t,z)) H
  simp only [together,packages,map_bind,Functor.map_map,tail]
  exact EvalDistEq.bind_const (k 0) _

variable {X W : Fin P → Type} {X₀ W₀ : Type}
    (b : ∀ i, Method U (S i) (X i) (Y i) (W i))
    (pp : ∀ j, Plugin q c allowed j (b j))
    (verify : I → PK' → (Fin L → F) → A' → Prop)
    (ctx : I → Context) (ok : ∀ x, allowed x (ctx x))
    (a : Method U S₀ X₀ Y₀ W₀)
    (cp : Port (change q verify ctx) c 0 a)

local notation "req" => change q verify ctx
local notation "reuse" => (fun j => Plugin.reuse (pp j) verify ctx)
local notation "system" => assembled req c allowed a b cp reuse ok
local notation "adapters" => within req c allowed a b cp reuse ok

open Composite

def portLaw (x : I) (w : (q x).Witness) : ProbComp (U × (Fin N → G) × (∀ i, Pack S Y i)) := do
  let u ← c.setup
  let e ← c.tape N u
  let v := view (q x) c u w e
  (fun y => (u,v,y)) <$> together (S := S) (Y := Y)
    (fun j => id <$> (b j).setup)
    (fun j h => (b j).prove h u ((pp j).input x (ctx x) v (v ∘ (q x).select j))
      ((pp j).write x (openings (q x) w e j.succ, w.aux j)))

theorem projected (x : I) (pk' : PK') (w : (q x).Witness) (w' : A') (dummy : F) :
    visible <$> (protocol system c adapters dummy).honest () (x,pk')
      ⟨x,issue (q x) (verify x) (ctx x) w w'⟩ =ᵈ
    portLaw q c allowed b pp ctx x w := by
  erw [real system c adapters dummy x pk' (issue (q x) (verify x) (ctx x) w w'),Functor.map_map,present,map_bind,portLaw]
  refine EvalDistEq.bind_right _ fun u => ?_
  rw [Functor.map_map]
  exact ports_only (S := S) (Y := Y) (S₀ := S₀) (Y₀ := Y₀)
    u _ _ _ _


def fakeLaw (x : I) (dummy : F) :
    ProbComp (U × (Fin N → G) × (∀ i, Pack S Y i)) := do
  let u ← c.setup
  let v ← (c.withDummy dummy).zeros N u
  (fun y => (u,v,y)) <$> together (S := S) (Y := Y)
    (fun j => (b j).simulated)
    (fun j h => (b j).simulate h u ((pp j).input x (ctx x) v (v ∘ (q x).select j)))

theorem fake_projected (x : I) (pk' : PK') (dummy : F) :
    visible <$> (protocol system c adapters dummy).fake () (x,pk') =ᵈ
      fakeLaw q c allowed b pp ctx x dummy := by
  erw [simulated system c adapters dummy x pk',Functor.map_map,simulate,map_bind,fakeLaw]
  refine EvalDistEq.bind_right _ fun u => ?_
  rw [Functor.map_map]
  exact ports_only (S := S) (Y := Y) (S₀ := S₀) (Y₀ := Y₀)
    u _ _ _ _

variable {K B H V Z D : Type} (r : I → K → (Fin L → F) → B → Prop)
    (extra : Method U H V Z D)
    (ep : Port (change q r ctx) c 0 extra)
local notation "other" => assembled (change q r ctx) c allowed extra b ep
  (fun j => Plugin.reuse (pp j) r ctx) ok
local notation "supporting" => within (change q r ctx) c allowed extra b ep
  (fun j => Plugin.reuse (pp j) r ctx) ok

/-- The projections agree jointly. This is stronger than comparing
one predicate transcript at a time. Neither the credential proof
nor the core's public parameters occur in this projection. -/
theorem invariant (x : I) (pk' : PK') (k : K) (w : (q x).Witness) (w' : A')
    (z : B) (dummy : F) :
    (visible <$> (protocol system c adapters dummy).honest () (x,pk')
      ⟨x,issue (q x) (verify x) (ctx x) w w'⟩ =ᵈ
     visible <$> (protocol other c supporting dummy).honest () (x,k)
      ⟨x,issue (q x) (r x) (ctx x) w z⟩) ∧
    (visible <$> (protocol system c adapters dummy).fake () (x,pk') =ᵈ
     visible <$> (protocol other c supporting dummy).fake () (x,k)) :=
  ⟨(projected q c allowed b pp verify ctx ok a cp x pk' w w' dummy).trans
      (projected q c allowed b pp r ctx ok extra ep x k w z dummy).symm,
    (fake_projected q c allowed b pp verify ctx ok a cp x pk' dummy).trans
      (fake_projected q c allowed b pp r ctx ok extra ep x k dummy).symm⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
