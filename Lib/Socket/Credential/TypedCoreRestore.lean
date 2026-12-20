-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicProjection

/-! # Restoring the credential-specific part of a presentation

Recover the complete simulated law from the predicate projection and
the local core simulator. On the real law the same operation costs
at most the core error alone, even if predicates have no privacy
guarantee and the commitments reveal the messages. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Restore

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description) (z : Stmt d) (pk : d.PK)

abbrev CorePair := d.S₀ × d.Y₀
abbrev Predicates := ∀ j, Local d j
local notation "CD" => coreSystem d.c d.verify d.core
local notation "sys" => system d.c d.verify d.phi d.core d.plugins
local notation "inst" => links d.c d.verify d.phi d.core d.plugins

def joinAll (u : d.U) (v : Vector d) (b : CorePair d) (rest : Predicates d) :
    Visible.Full d :=
  Composite.publish (S := Slots d.S₀ d.S) (Y := Slots d.Y₀ d.Y)
    (u,v,Fin.cons (α := Pack (Slots d.S₀ d.S) (Slots d.Y₀ d.Y)) b rest)

def fresh (u : d.U) (v : Vector d) : ProbComp (CorePair d) :=
  (CD).proof.fake u (coreInput z pk v)

def add (t : Projection d) : ProbComp (Visible.Full d) :=
  (fun b => joinAll d t.1 t.2.1 b t.2.2) <$> fresh d z pk t.1 t.2.1

def both (u : d.U) (v : Vector d) (x : ProbComp (CorePair d))
    (y : ProbComp (Predicates d)) : ProbComp (Visible.Full d) :=
  x >>= fun b => joinAll d u v b <$> y

theorem shuffle (u : d.U) (v : Vector d) (y : ProbComp (Predicates d)) :
    both d u v (fresh d z pk u v) y =ᵈ
      (((fun a => (u,v,a)) <$> y) >>= add d z pk) := by
  simp only [both,add,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem simulated (g : PublicSampler.Law d) :
    (PublicSampler.protocol d g).fake () (z,pk) =ᵈ
      (projectedSampler d z g pk >>= add d z pk) := by
  refine (Composite.finishLaw sys d.c inst d.dummy z pk g).trans ?_
  refine EvalDistEq.trans ?_ (((afterSampler d z g pk).bind_left (add d z pk)).symm)
  rw [bind_assoc]
  refine EvalDistEq.bind_right _ fun p => ?_
  simp only [Composite.finish,finishSimulation,together,packages,map_bind,Functor.map_map]
  exact shuffle d z pk p.1 p.2 (packages (fake d z p.1 p.2))

variable (w : Visible.Witness d)

def orig (u : d.U) (r : Tape d) :=
  (CD).proof.honest u (coreInput z pk (commitments d z w.1 u r)) (w.1,w.2.1,r)

def rest (u : d.U) (r : Tape d) :=
  packages (honest d z w.1 w.2.2 u (commitments d z w.1 u r) r)

theorem full :
    d.protocol.honest () (z,pk) w =ᵈ
      (do let u ← d.c.setup
          let r ← d.c.tape d.N u
          both d u (commitments d z w.1 u r) (orig d z pk w u r) (rest d z w u r)) := by
  unfold Description.protocol
  erw [honest_eq,Composite.real,Abstract.present,map_bind]
  refine EvalDistEq.bind_right _ fun u => ?_
  unfold presentAt
  refine (((twoStage_law _ _ _ _).map (Prod.mk u)).map Composite.publish).trans ?_
  have E : (((sys).system z).params u) = (fun i => (d.point.methods i).setup) := by
    funext j
    exact id_map _
  simp only [map_bind,Functor.map_map,together,packages,E]
  rfl

theorem localLaw (ok : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Private δ) (u : d.U) (r : Tape d) :
    distance (orig d z pk w u r) (fresh d z pk u (commitments d z w.1 u r)) ≤ δ :=
  safe u (coreInput z pk (commitments d z w.1 u r)) (w.1,w.2.1,r)
    ⟨ok.1,ok.2.1,fun _ => rfl⟩

theorem rebuild (ok : d.task.relation () (z,pk) w)
    (δ : ℝ≥0∞) (safe : (CD).proof.Private δ) :
    distance (d.protocol.honest () (z,pk) w)
      (law d z w.1 w.2.2 >>= add d z pk) ≤ δ := by
  let : MeasurableSpace (Visible.Full d) := ⊤
  refine (measureETVDist_congr (full d z pk w) EvalDistEq.rfl).trans_le ?_
  rw [law,bind_assoc]
  refine (distance_bind _ _ _ _ (le_of_eq (distance_self _))
    (b := δ) ?_).trans (zero_add _).le
  intro u
  rw [bind_assoc]
  refine (distance_bind _ _ _ _ (le_of_eq (distance_self _))
    (b := δ) ?_).trans (zero_add _).le
  intro r
  let v := commitments d z w.1 u r
  refine (measureETVDist_congr EvalDistEq.rfl (shuffle d z pk u v (rest d z w u r)).symm).trans_le ?_
  exact (Session.postprocess _ _ (fun b => joinAll d u v b <$> rest d z w u r)).trans
    (localLaw d z pk w ok δ safe u r)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Restore
