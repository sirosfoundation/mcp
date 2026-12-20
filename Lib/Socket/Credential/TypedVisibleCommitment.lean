-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPublicPrefix

/-! # What one published commitment reveals

Each committed position is observable along with its commitment
parameters. This lower bound does not require any security assumption
on the local algorithms. It applies to their actual honest distribution. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Visible

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue
variable (d : Description)

abbrev Full := Params d × Output d
abbrev Witness := Values d × d.A × Parameters d.Aux

def see (j : Fin d.N) (z : Full d) := (z.1.1,z.2.1 j)

def shown (a : d.F) :=
  Commitment.exposed d.c.setup (fun u => d.c.apply u a <$> d.c.coins u)

variable (z : Stmt d) (pk : d.PK) (w : Witness d) (j : Fin d.N)

private theorem discardTwo {A B C : Type} (p : ProbComp A) (q : ProbComp B) (v : C) :
    (do let _ ← p
        let _ ← q
        pure v) =ᵈ (pure v : ProbComp C) :=
  (EvalDistEq.bind_const p _).trans (EvalDistEq.bind_const q _)

theorem real :
    see d j <$> d.protocol.honest () (z,pk) w =ᵈ
      shown d (w.1 (z.committed j)) := by
  simp only [SystemProof.honest,Description.protocol,algorithms,packet,publicSetup,
    shown,Commitment.exposed,present,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,see]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const d.core.setup _)
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const
    (packages (Y := d.S) (fun i => (d.plugins i).setup)) _)
  refine EvalDistEq.bind_right _ fun s => ?_
  have H := (packages_marginal (Y := fun _ : Fin d.N => d.R)
    (fun _ => d.c.coins u) j).map (fun r => (u,d.c.apply u (w.1 (z.committed j)) r))
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H
  refine EvalDistEq.trans ?_ H
  refine EvalDistEq.bind_right _ fun ρ => ?_
  exact discardTwo _ _ _

theorem fake :
    see d j <$> d.protocol.fake () (z,pk) =ᵈ shown d d.dummy := by
  simp only [SystemProof.fake,Description.protocol,algorithms,packet,simulatedSetup,
    shown,Commitment.exposed,simulate,Commitment.zeros,Commitment.withDummy,map_eq_bind_pure_comp,bind_assoc,pure_bind,
    Function.comp_def,see]
  refine EvalDistEq.bind_right d.c.setup fun u => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const d.core.simulated _)
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const
    (packages (Y := d.S) (fun i => (d.plugins i).simulated)) _)
  refine EvalDistEq.bind_right _ fun s => ?_
  have H := (packages_marginal (Y := fun _ : Fin d.N => d.G)
    (fun _ => d.c.apply u d.dummy <$> d.c.coins u) j).map (Prod.mk u)
  simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H
  refine EvalDistEq.trans ?_ H
  refine EvalDistEq.bind_right _ fun v => ?_
  exact discardTwo _ _ _


/-- Any two ways of satisfying the same public request are at least
as distinguishable as the commitments in the requested public slot. -/
theorem distinguish (w' : Witness d) :
    distance (shown d (w.1 (z.committed j))) (shown d (w'.1 (z.committed j))) ≤
      distance (d.protocol.honest () (z,pk) w) (d.protocol.honest () (z,pk) w') := by
  let : MeasurableSpace (d.U × d.G) := ⊤
  exact (measureETVDist_congr (real d z pk w j).symm (real d z pk w' j).symm).trans_le
    (distance_map _ _ _)

/-- The concrete dummy-commitment simulator has to match this public
marginal for every committed message that occurs in a true input. -/
theorem necessary (δ : ℝ≥0∞) (priv : d.protocol.Private δ)
    (ok : d.task.relation () (z,pk) w) :
    distance (shown d (w.1 (z.committed j))) (shown d d.dummy) ≤ δ := by
  let : MeasurableSpace (d.U × d.G) := ⊤
  exact (measureETVDist_congr (real d z pk w j).symm (fake d z pk j).symm).trans_le
    ((distance_map _ _ _).trans (priv () (z,pk) w ok))

def Covered : Prop :=
  ∀ a : d.F, ∃ (s : Stmt d) (key : d.PK) (v : Witness d) (slot : Fin d.N),
    d.task.relation () (s,key) v ∧ v.1 (s.committed slot) = a

theorem needed (cover : Covered d) (priv : d.protocol.Private 0) : d.c.PublicHiding := by
  have law (a : d.F) : shown d a =ᵈ shown d d.dummy := by
    obtain ⟨s,key,v,slot,ok,rfl⟩ := cover a
    let : MeasurableSpace (d.U × d.G) := ⊤
    have H := le_antisymm (necessary d s key v slot 0 priv ok) zero_le
    have E := (measureETVDist_eq_zero_iff _ _).mp H
    intro event
    rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete,E]
  exact fun a b => (law a).trans (law b).symm

theorem iff_hiding (cover : Covered d)
    (localProofs : ∀ i, (d.point.methods i).proof.Private 0) :
    d.protocol.Private 0 ↔ d.c.PublicHiding := by
  refine ⟨needed d cover,fun h => ?_⟩
  have H := Composite.privacy d.point.whole d.c
    (installed d.point.request d.c d.point.methods d.point.ports)
    d.dummy (fun _ => 0) localProofs h
  simp only [Finset.sum_const_zero] at H
  exact private_view d.c d.verify d.phi d.core d.plugins d.dummy 0 H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Visible
