-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ConditionalReading
import Socket.Credential.PublicParameters
import Socket.Credential.IndependentChallenge

/-! # Projecting a stateful issuance onto one independent challenge

A local prover samples all other coordinates and an auxiliary
seed conditional on them. Its own parameter still comes from its
challenger. The recovery procedure takes the real public parameters
and wallet state, and reconstructs just this one seed. -/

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

variable (i : Fin (P+1))
local notation "Env" => U × Others S i

structure Plan where
  Seed : Type
  coins : (U × Others S i) → ProbComp Seed
  showAt : (U × Others S i) → S i → Seed → T
  restore : (U × Others S i) → S i → T → ProbComp Seed
  law : ∀ z s,
    (do let t ← μ (z.1,insertAt i z.2 s)
        let r ← restore z s t
        pure (t,r)) =ᵈ
      (do let r ← coins z
          pure (showAt z s r,r))

variable (v : Plan μ i)

def pairs :=
  packet (Independent.auxiliary c.setup k.params i) v.coins

abbrev Tape := (U × Others S i) × v.Seed

theorem conditional {B : Type} (q : ProbComp (S i))
    (ind : ∀ u, k.params u i =ᵈ q)
    (g : (U × Others S i) → S i → T → v.Seed → ProbComp B) :
    (do let x ← start (k := k) c μ
        let z := (x.1,omitAt i x.2.1)
        let s := x.2.1 i
        let r ← v.restore z s x.2.2
        g z s x.2.2 r) =ᵈ
      (do let s ← q
          let y ← pairs (k := k) c μ i v
          g y.1 s (v.showAt y.1 s y.2) y.2) := by
  let aux := Independent.auxiliary c.setup k.params i
  let f := fun z : Env => fun s : S i => do
    let r ← v.coins z
    g z s (v.showAt z s r) r
  let post := fun h : U × Parameters S => do
    let t ← μ h
    let z := (h.1,omitAt i h.2)
    let r ← v.restore z (h.2 i) t
    g z (h.2 i) t r
  have H := (Independent.restore c.setup k.params i).symm.bind_left post
  simp only [start,post,map_eq_bind_pure_comp,bind_assoc,pure_bind,omit_insert,
    givenAt,Function.comp_def] at H ⊢
  refine H.trans ?_
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_bind_swap aux q f).trans ?_)
  · refine EvalDistEq.bind_right aux fun z => ?_
    refine EvalDistEq.trans ?_ ((ind z.1).bind_left (f z))
    refine EvalDistEq.bind_right _ fun s => ?_
    have J := (v.law z s).bind_left fun h => g z s h.1 h.2
    simpa only [f,bind_assoc,pure_bind] using J
  · simp only [pairs,packet,f,aux,bind_assoc,map_eq_bind_pure_comp,
      pure_bind,Function.comp_def]
    exact EvalDistEq.rfl

variable {i} {X W : Type} {f : Individual.Task U (S i) X (Y i) W}
    (a : Adapter m c i f)

def prover : Individual.Prover Unit (S i) (U × X) (Y i) (Tape μ i v) where
  coins := pairs (k := k) c μ i v
  choose _ s t :=
    let x := t.1
    let o := b.prove x.1 (insertAt i x.2 s) (v.showAt x s t.2)
    ((x.1,a.statement o.index o.issuer o.commitments),o.proofs i)

variable (r : Individual.Extractor Unit (S i) (Tape μ i v) W)

def read : ReadAt m b i := fun x => do
  let z := (x.1,omitAt i x.2.1)
  let s := x.2.1 i
  let y ← v.restore z s x.2.2
  Option.map (a.decode (sent b x).index) <$> r () s (z,y)

def back (z : Unit × S i × Tape μ i v × Option W) : Projected m b i :=
  let y := z.2.2.1
  let t := v.showAt y.1 z.2.1 y.2
  expanded m c b a (y.1,z.2.1,t,z.2.2.2)

variable (q : ProbComp (S i)) (ind : ∀ u, f.setup u =ᵈ q)

include ind in
theorem run :
    localRun m c b μ i (read m c b μ v a r) =ᵈ
      back m c b μ v a <$> (f.single q).trial (pure ()) (prover m c b μ v a) r := by
  let g := fun (z : U × Others S i) (s : S i) (t : T) (y : v.Seed) =>
    (fun w => expanded m c b a (z,s,t,w)) <$> r () s (z,y)
  have H := conditional (k := k) c μ i v q (fun u => (a.params u) ▸ ind u) g
  simp only [g,expanded,map_eq_bind_pure_comp,
    Function.comp_def] at H
  simp only [localRun,read,back,expanded,Individual.Task.trial,Individual.Task.single,
    prover,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  refine EvalDistEq.trans ?_ H
  refine EvalDistEq.bind_right _ fun x => ?_
  refine EvalDistEq.bind_right _ fun y => ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  rw [insert_omit]

include ind in
theorem transfer :
    Pr{let z ← localRun m c b μ i (read m c b μ v a r)}[missed m c b i z] ≤
      (f.single q).error (pure ()) (prover m c b μ v a) r := by
  rw [(run m c b μ v a r q ind).prEvent_eq,prEvent_map]
  refine prEvent_mono _ _ _ (fun z hz => ?_)
  let y := z.2.2.1
  exact missed_bad m c b a (y.1,z.2.1,v.showAt y.1 z.2.1 y.2,z.2.2.2) hz

end Socket.Credential.Disclosure.Abstract.Selected.Side.Conditional
