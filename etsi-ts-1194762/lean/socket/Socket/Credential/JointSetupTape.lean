-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectionTape
import Socket.Credential.VisibleSetup

/-! # Reconstruct the auxiliary tape once for all projected provers

Each subprotocol generates independent public parameters from a private
draw. To project at index i, install the challenger's parameter there.
The projected prover is still given a full private tape. The draw at i
is unused and can be read by its extractor. In the joint analysis this
unused draw has to be replaced with fresh coins. Giving the extractor
the hidden coins for its own challenge would change the experiment. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {S Z : Fin n → Type} {U : Type}

structure Ceremony (U : Type) (S Z : Fin n → Type) where
  draw : (i : Fin n) → ProbComp (Z i)
  make : U → (i : Fin n) → Z i → S i
  reconstruct : U → Parameters S → ProbComp (Parameters Z)

namespace Ceremony

variable (k : Ceremony U S Z)

def params (u : U) (i : Fin n) := k.make u i <$> k.draw i

def publish (u : U) (v : Parameters Z) : Parameters S := fun i => k.make u i (v i)

def install (u : U) (i : Fin n) (a : S i) (v : Parameters Z) : Parameters S :=
  Function.update (k.publish u v) i a

theorem given (u : U) (i : Fin n) (a : S i) (v : Parameters Z) :
    k.install u i a v i = a := Function.update_self _ _ _

theorem refresh_unused (u : U) (i : Fin n) (v : Parameters Z) (t : Z i) :
    k.install u i (k.make u i (v i)) (Function.update v i t) = k.publish u v := by
  funext j
  by_cases e : j = i
  · subst j
    rw [given]
    rfl
  · simp only [install,Function.update_of_ne e,publish]

def installed (u : U) : ProbComp (Parameters S × Parameters Z) := do
  let v ← packages k.draw
  pure (k.publish u v,v)

def marked (u : U) (i : Fin n) : ProbComp (Parameters S × Parameters Z) := do
  let a ← k.params u i
  let v ← packages k.draw
  pure (k.install u i a v,v)

def replace (i : Fin n) (x : Parameters S × Parameters Z) := do
  let t ← k.draw i
  pure (x.1,Function.update x.2 i t)

/-- Under a real setup draw each refreshed tape is distributed exactly
like the local prover's random tape, jointly with the installed tuple. -/
theorem one_challenge (u : U) (i : Fin n) :
    (k.installed u >>= k.replace i) =ᵈ k.marked u i := by
  have H := (SetupTape.interchange k.draw i).map
    (fun z => (k.install u i (k.make u i z.1) z.2,z.2))
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,refresh_unused] at H
  simp only [installed,replace,marked,params,bind_assoc,pure_bind,bind_map_left]
  exact H

/-- This is the joint reader's actual operation. Its input is public. -/
def reconstructed (u : U) : ProbComp (Parameters S × Parameters Z) := do
  let a ← packages (k.params u)
  Prod.mk a <$> k.reconstruct u a

noncomputable def fee (p : ProbComp U) :=
  Session.average p (fun u => Session.tv (k.reconstructed u) (k.installed u))

theorem fee_le (p : ProbComp U) {ε : ℝ≥0∞}
    (law : ∀ u ∈ support p, Session.tv (k.reconstructed u) (k.installed u) ≤ ε) :
    k.fee p ≤ ε := Session.average_le _ _ law

theorem fee_zero (p : ProbComp U)
    (law : ∀ u ∈ support p, k.reconstructed u =ᵈ k.installed u) :
    k.fee p = 0 := by
  let : MeasurableSpace (Parameters S × Parameters Z) := ⊤
  exact le_antisymm (k.fee_le p (ε := 0) fun u hu =>
    le_of_eq ((measureETVDist_eq_zero_iff _ _).mpr (law u hu).evalDist_eq)) zero_le

def publicDraw (U : Type) (q : (i : Fin n) → ProbComp (S i)) : Ceremony U S S where
  draw := q
  make _ _ := id
  reconstruct _ a := pure a

theorem public_free (p : ProbComp U) (q : (i : Fin n) → ProbComp (S i)) :
    (publicDraw U q).fee p = 0 := by
  refine fee_zero _ _ fun u _ => ?_
  have E : (publicDraw U q).params u = q := by
    funext j
    simp only [params,publicDraw,id_map]
  rw [reconstructed,E,installed]
  simp only [map_pure,publicDraw]
  exact EvalDistEq.rfl

end Ceremony

end Socket.Credential.Independent
