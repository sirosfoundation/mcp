-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IndependentProduct

/-! # One proof system, one public challenge

An individual proof game has no credential-specific operation. The
prover sees the common public input and this system's own public setup,
and chooses a statement and proof. Its extractor is given exactly those
public parameters and the prover's tape. An external program class can
specify which provers and extractors are admitted. This file does not
assert running time bounds for any such class. -/

namespace Socket.Credential.Individual

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {U S X W Y T : Type}

/-- W includes every part of the local witness, including openings
when the proof is about commitments. -/
structure Task (U S X Y W : Type) where
  setup : U → ProbComp S
  check : U → S → X → Y → Prop
  relation : U → X → W → Prop

structure Prover (U S X Y T : Type) where
  coins : ProbComp T
  choose : U → S → T → X × Y

abbrev Extractor (U S T W : Type) := U → S → T → ProbComp (Option W)

structure Admissible (U S X Y W : Type) where
  prover : ∀ T, Prover U S X Y T → Prop
  reader : ∀ T, Prover U S X Y T → Extractor U S T W → Prop

namespace Task

variable (f : Task U S X Y W) (p : ProbComp U) (b : Prover U S X Y T)
    (e : Extractor U S T W)

/-- Preserve the actual prover tape in the analysis. It determines
both the chosen local instance and its submitted proof. -/
def trial : ProbComp (U × S × T × Option W) := do
  let u ← p
  let a ← f.setup u
  let t ← b.coins
  let w ← e u a t
  pure (u,a,t,w)

def bad (z : U × S × T × Option W) :=
  let v := b.choose z.1 z.2.1 z.2.2.1
  f.check z.1 z.2.1 v.1 v.2 ∧ ¬ ∃ w, z.2.2.2 = some w ∧ f.relation z.1 v.1 w

noncomputable def error : ℝ≥0∞ :=
  Pr{let z ← f.trial p b e}[f.bad b z]

def Knowledge (allowed : Admissible U S X Y W) (ε : ℝ≥0∞) : Prop :=
  ∀ (T : Type) (b : Prover U S X Y T), allowed.prover T b →
    ∃ e : Extractor U S T W, allowed.reader T b e ∧ f.error p b e ≤ ε

/-- Adding the reader leaves even the unfiltered statement and proof
distribution intact. -/
theorem original :
    (fun z => b.choose z.1 z.2.1 z.2.2.1) <$> f.trial p b e =ᵈ
      (do let u ← p
          let a ← f.setup u
          b.choose u a <$> b.coins) := by
  simp only [trial,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_right _ fun _ =>
    EvalDistEq.bind_right _ fun _ => ?_
  exact EvalDistEq.bind_const _ _

end Task

end Socket.Credential.Individual
