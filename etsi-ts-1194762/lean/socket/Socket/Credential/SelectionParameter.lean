-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedCoreTheorem
import Socket.Credential.TypedLinkGame

/-! # A test for adaptive choice after public setup

A synthetic extra observation depends on an independently chosen
public label and a true witness. The underlying relation and verifier
are the original ones. We bound fixed-statement simulation loss by
the matching-label probability and preserve the original knowledge
bound under explicit class closure. This is a separation of games. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual
variable {U S X Y W I T : Type} [DecidableEq I]
    (seed : ProbComp I) (label : X → I) (bit : W → Bool)
    (a : Algorithms U S X Y W) (R : U → X → W → Prop)

def annotate : Algorithms U (S × I) X (Y × Bool) W where
  setup := packet a.setup (fun _ => seed)
  check u s x y := a.check u s.1 x y.1
  prove s u x w := (fun y => (y,if s.2 = label x then bit w else false)) <$> a.prove s.1 u x w
  simulated := packet a.simulated (fun _ => seed)
  simulate s u x := (fun y => (y,false)) <$> a.simulate s.1 u x

local notation "orig" => (a.forRelation R)
local notation "test" => (Algorithms.forRelation (annotate seed label bit a) R)

def mark (i : I) (b : Bool) (z : S × Y) := ((z.1,i),(z.2,b))

omit [DecidableEq I] in
theorem law (s : ProbComp S) (y : S → ProbComp Y) (flag : I → Bool) :
    packet (packet s (fun _ => seed)) (fun v =>
      (fun p => (p,flag v.2)) <$> y v.1) =ᵈ
      (do let i ← seed
          mark i (flag i) <$> packet s y) := by
  simp only [packet,mark,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem complete (h : (orig).proof.Complete) : (test).proof.Complete := by
  intro u x w ok
  have E := h u x w ok
  have A := law seed a.setup (fun s => a.prove s u x w)
    (fun i => if i = label x then bit w else false)
  change Pr{let z ← (test).proof.honest u x w}[a.check u z.1.1 x z.2.1] = 1
  erw [A.prEvent_eq]
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨i,_,hz⟩ := hz
  rw [support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  exact (prEvent_eq_one_iff _ _).mp E v hv

theorem fixed_private (δ η : ℝ≥0∞)
    (rare : ∀ i, Pr{let j ← seed}[j = i] ≤ η) (h : (orig).proof.Private δ) :
    (test).proof.Private (η + δ) := by
  intro u x w ok
  let : MeasurableSpace I := ⊤
  let : MeasurableSpace (S × Y) := ⊤
  let : MeasurableSpace ((S × I) × Y × Bool) := ⊤
  let f := fun i => mark i (if i = label x then bit w else false) <$> (orig).proof.honest u x w
  let g := fun i : I => mark i false <$> (orig).proof.fake u x
  have H := law seed a.setup (fun s => a.prove s u x w)
    (fun i => if i = label x then bit w else false)
  have D := law seed a.simulated (fun s => a.simulate s u x) (fun _ => false)
  refine (measureETVDist_congr H D).trans_le ?_
  have step := measureETVDist_bind_bind_le_of_bad seed f g
    Measurable.of_discrete Measurable.of_discrete
    (bad := {i | i = label x}) MeasurableSet.of_discrete δ (by
      refine ae_evalDist_of_forall_mem_support seed (fun i _ safe => ?_)
      have ne : i ≠ label x := safe
      simp only [f,g,ne,ite_false]
      exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans (h u x w ok))
  refine step.trans (add_le_add ?_ (mul_le_of_le_one_right' (evalDist_apply_le_one seed _)))
  rw [← prEvent_eq_evalDist_of_discrete seed (fun i => i = label x)]
  exact rare _

abbrev Sender (S X Y U I T : Type) := Individual.Prover Unit (S × I) (U × X) (Y × Bool) T

def project (p : Sender S X Y U I T) : Individual.Prover Unit S (U × X) Y (I × T) where
  coins := packet seed (fun _ => p.coins)
  choose _ s t :=
    let z := p.choose () (s,t.1) t.2
    (z.1,z.2.1)

def unpack (e : Extractor Unit S (I × T) W) : Extractor Unit (S × I) T W :=
  fun _ s t => e () s.1 (s.2,t)

structure Closure (r : Rules U S X Y W) (r' : Rules U (S × I) X (Y × Bool) W) : Prop where
  prover : ∀ T (p : Sender S X Y U I T), r'.prover T p → r.prover _ (project seed p)
  read : ∀ T (p : Sender S X Y U I T), r'.prover T p →
    ∀ e, r.reader _ (project seed p) e → r'.reader T p (unpack e)

theorem same_error (p : Sender S X Y U I T) (e : Extractor Unit S (I × T) W) :
    ((test).task.single (test).setup).error (pure ()) p (unpack e) =
      ((orig).task.single (orig).setup).error (pure ()) (project seed p) e := by
  let f := fun z : Unit × S × (I × T) × Option W =>
    (z.1,(z.2.1,z.2.2.1.1),z.2.2.1.2,z.2.2.2)
  have E : ((test).task.single (test).setup).trial (pure ()) p (unpack e) =
      f <$> ((orig).task.single (orig).setup).trial (pure ()) (project seed p) e := by
    simp only [Task.trial,Task.single,Algorithms.forRelation,annotate,project,unpack,
      f,packet,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  rw [Task.error,E,prEvent_map]
  rfl

theorem laws (r : Rules U S X Y W) (r' : Rules U (S × I) X (Y × Bool) W)
    (ε δ η : ℝ≥0∞) (rare : ∀ i, Pr{let j ← seed}[j = i] ≤ η)
    (ok : Closure seed r r') (base : Laws orig r ε δ) :
    Laws test r' ε (η+δ) := by
  refine ⟨complete seed label bit a R base.complete,?_,
    fixed_private seed label bit a R δ η rare base.privateView⟩
  intro T p allow
  obtain ⟨e,good,small⟩ := base.knowledge _ _ (ok.prover T p allow)
  exact ⟨unpack e,ok.read T p allow e good,
    (same_error seed label bit a R p e).trans_le small⟩

theorem uniform [Fintype I] [SampleableType I] (x : I) :
    Pr{let j ← ($ᵗ I : ProbComp I)}[j = x] = (Fintype.card I : ℝ≥0∞)⁻¹ := by
  rw [SampleableType.prEvent_uniformSample]
  simp [Finset.filter_eq']

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.SelectionTest
