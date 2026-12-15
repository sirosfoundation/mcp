-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalParameters

/-! # Projecting a prover with its literal private setup tape

When a local prover creates other public parameters, its extractor
can depend on the coins used to create those parameters. Rerunning
their setup unconditionally would generally change the proof that
is to be explained. A sufficient condition is an explicit sampler
for those coins from the public tuple. Its output together with
the public tuple must have the right joint law.

This file supplies one construction. A product sampler exposes a full
auxiliary draw to the projected prover. At the challenged index the
public parameter is installed in place of its auxiliary draw. To
reconstruct the auxiliary tape, resample that unused component and
use a joint reconstruction kernel for the rest. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {S : Fin n → Type} {U T : Type}
    (params : U → (j : Fin n) → ProbComp (S j)) (i : Fin n)

abbrev Parameters {n : ℕ} (S : Fin n → Type) := ∀ j, S j

/-- All setup random variables in this definition are private to the
projection algorithm. Reconstruction receives the public tuple only. -/
structure ProjectionTape (_params : U → (j : Fin n) → ProbComp (S j)) (i : Fin n) (T : Type) where
  coins : ProbComp T
  install : U → S i → T → Parameters S
  given : ∀ u a t, install u a t i = a
  recover : U → Parameters S → ProbComp T

namespace ProjectionTape
variable {params i} (p : ProjectionTape params i T)

def projected (u : U) : ProbComp (Parameters S × T) := do
  let a ← params u i
  let t ← p.coins
  pure (p.install u a t,t)

def reconstructed (u : U) : ProbComp (Parameters S × T) := do
  let s ← packages (params u)
  let t ← p.recover u s
  pure (s,t)

def Exact (u : U) := p.reconstructed u =ᵈ p.projected u

end ProjectionTape

/-- Efficient generation of the setup tuple is a separate issue
from efficient reconstruction of a tape for an existing tuple. -/
structure SetupTape (T : Type) where
  coins : ProbComp T
  generate : U → T → Parameters S
  recover : U → Parameters S → ProbComp T
  joint : ∀ u,
    (do let s ← packages (params u)
        Prod.mk s <$> recover u s) =ᵈ
      (fun t => (generate u t,t)) <$> coins

namespace SetupTape
variable {params} (a : SetupTape params T)

/-- Swapping an independent draw with its public coordinate preserves the joint law. This is stronger than equality
of the distribution of the public parameter tuple alone. -/
theorem interchange (q : (j : Fin n) → ProbComp (S j)) (j : Fin n) :
    (do
      let s ← packages q
      let t ← q j
      pure (s j,Function.update s j t)) =ᵈ
    (do
      let t ← q j
      let s ← packages q
      pure (t,s)) := by
  let finish (s : Parameters S) := do
    let t ← q j
    pure (s j,Function.update s j t)
  have E := (install_parameter q j).symm.bind_left finish
  simp only [bind_assoc,bind_map_left,finish,Function.update_self,Function.update_idem] at E
  refine E.trans (EvalDistEq.bind_right _ fun t => ?_)
  have H := (resample q j).map (Prod.mk t)
  rw [map_bind,map_eq_bind_pure_comp] at H
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at H
  exact H

def project : ProjectionTape params i T where
  coins := a.coins
  install u x tape := Function.update (a.generate u tape) i x
  given _ _ _ := Function.update_self _ _ _
  recover u s := do
    let x ← params u i
    a.recover u (Function.update s i x)

theorem project_exact (u : U) : (a.project i).Exact u := by
  let finish := fun v : S i × Parameters S => do
    let t ← a.recover u v.2
    pure (Function.update v.2 i v.1,t)
  have swap := (interchange (params u) i).bind_left finish
  simp only [finish,bind_assoc,pure_bind,Function.update_idem,Function.update_eq_self] at swap
  unfold ProjectionTape.Exact ProjectionTape.reconstructed ProjectionTape.projected
  simp only [project,bind_assoc]
  refine swap.trans (EvalDistEq.bind_right _ fun h => ?_)
  let install := fun v : Parameters S × T => (Function.update v.1 i h,v.2)
  have H := (a.joint u).map install
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at H
  exact H

end SetupTape

end Socket.Credential.Independent
