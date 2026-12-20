-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OtherParameters
import Socket.Credential.LocalChallengeAdapter

/-! # One statement and independent public auxiliary inputs

A projected prover receives the other public coordinates, together
with the common public input. The challenged system samples its own
parameter. Neither algorithm receives coins used by the setup. The
auxiliary assumption is about one extractor covering the joint input
distribution, including the prover's own private randomness. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T


abbrev ReadAt (i : Fin (P+1)) :=
  (x : U × Parameters S × T) → ProbComp (Option (Evidence (active m b x) R i))

abbrev Family := (i : Fin (P+1)) → ReadAt m b i

variable (e : Family m b)

def actual : ProbComp (Actual m b) := do
  let x ← original k c b
  Sigma.mk x <$> packages (fun i => e i x)

theorem retained :
    (fun z => (z.1,sent b z.1)) <$> actual m c b e =ᵈ
      (fun x => (x,sent b x)) <$> original k c b := by
  simp only [actual,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _

def localRun (i : Fin (P+1)) (l : ReadAt m b i) : ProbComp (Projected m b i) := do
  let x ← original k c b
  Sigma.mk x <$> l x

theorem projection (i : Fin (P+1)) :
    project m b i <$> actual m c b e =ᵈ localRun m c b i (e i) := by
  rw [actual,localRun,map_bind]
  refine EvalDistEq.bind_right _ fun x => ?_
  have h := (packages_marginal (fun j => e j x) i).map
    (Sigma.mk (β := fun z : Base => Option (Evidence (active m b z) R i)) x)
  rw [Functor.map_map] at h ⊢
  exact h

variable {i : Fin (P+1)} {X W : Type}
    {f : Individual.Task U (S i) X (Y i) W}
    (a : Adapter m c i f)
    (r : Individual.Extractor (U × Others S i) (S i) T W)

def client : Individual.Prover (U × Others S i) (S i) X (Y i) T where
  coins := b.coins
  choose z h t :=
    let o := b.prove z.1 (insertAt i z.2 h) t
    (a.statement o.index o.issuer o.commitments,o.proofs i)

def reader : ReadAt m b i := fun x =>
  Option.map (a.decode (sent b x).index) <$>
    r (x.1,omitAt i x.2.1) (x.2.1 i) x.2.2

def expanded (z : (U × Others S i) × S i × T × Option W) : Projected m b i :=
  let v := (z.1.1,insertAt i z.1.2 z.2.1,z.2.2.1)
  ⟨v,z.2.2.2.map (a.decode (sent b v).index)⟩

theorem equality :
    localRun m c b i (reader m c b a r) =ᵈ
      expanded m c b a <$>
        (withOthers i f).trial (Independent.auxiliary c.setup k.params i) (client m c b a) r := by
  let finish (z : U × Parameters S) := do
    let t ← b.coins
    Sigma.mk (β := fun x : Base => Option (Evidence (active m b x) R i)) (z.1,z.2,t)
      <$> reader m c b a r (z.1,z.2,t)
  have H := (restore c.setup k.params i).symm.bind_left finish
  simp only [localRun,original,reader,withOthers,Individual.Task.trial,client,finish,expanded,
    a.params,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,omit_insert,givenAt] at H ⊢
  exact H

theorem missed_bad (z : (U × Others S i) × S i × T × Option W)
    (h : missed m c b i (expanded m c b a z)) :
    (withOthers i f).bad (client m c b a) z := by
  let v := (z.1.1,insertAt i z.1.2 z.2.1,z.2.2.1)
  let o := sent b v
  constructor
  · have H := h.1
    change checks (m.request o.index) (m.system o.index) z.1.1 o.issuer i
      (insertAt i z.1.2 z.2.1 i) o.commitments (o.proofs i) at H
    rw [givenAt] at H
    exact a.accept _ _ _ _ _ _ H
  · rintro ⟨w,ok,valid⟩
    exact h.2 ⟨a.decode o.index w,congrArg (Option.map (a.decode o.index)) ok,
      a.sound z.1.1 o.index o.issuer o.commitments w valid⟩

theorem transfer :
    Pr{let z ← localRun m c b i (reader m c b a r)}[missed m c b i z] ≤
      (withOthers i f).error (Independent.auxiliary c.setup k.params i) (client m c b a) r := by
  rw [(equality m c b a r).prEvent_eq,prEvent_map]
  exact prEvent_mono _ _ _ (missed_bad m c b a)

end Socket.Credential.Disclosure.Abstract.Selected.Side
