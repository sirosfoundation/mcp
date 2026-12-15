-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MarginalCommitment

/-! # A typed composition with a visible-parameter privacy failure

One credential, one predicate and one committed bit. Both local proof
systems have perfect completeness, zero knowledge error and exact
simulation. Every commitment marginal is uniform and binding is
perfect. The full public views are perfectly distinguishable. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev CoreInput := CoreStatement Bool Bool Unit Unit 1 1
abbrev Extra := PredicateStatement Bool Unit (Bool → Bool) 1 1 1

def authentication (_ : Unit) (_ : Fin 1 → Bool) (_ : Unit) : Prop := True

def predicateRule (_ : Fin 1) (_ : Fin 1 → Fin 1) (allow : Bool → Bool)
    (xs : List Bool) (_ : Unit) : Prop := ∀ b ∈ xs, allow b = true

def coreRead (u : Bool) (x : CoreInput) : AuthWitness Bool Unit Unit 1 1 :=
  (fun _ => flip u (x.context.2 0),(),fun _ => ())

def readExtra (u : Bool) (x : Extra) : EvidenceAt Bool Unit Unit 1 :=
  (fun j => (flip u (x.selected j),()),())

def coreAlg :=
  trivialProof (credential commitment authentication) coreRead

def extraAlg (j : Fin 1) :=
  trivialProof (predicate (L := 1) (N := 1) (Context := Unit) (width := fun _ => 1)
    (Public := fun _ => Bool → Bool) (Aux := fun _ => Unit) commitment predicateRule j)
    readExtra

def desc : Description where
  F := Bool
  R := Unit
  U := Bool
  G := Bool
  PK := Unit
  A := Unit
  Context := Unit
  L := 1
  N := 1
  P := 1
  width _ := 1
  Public _ := Bool → Bool
  Aux _ := Unit
  S₀ := Unit
  Y₀ := Unit
  S _ := Unit
  Y _ := Unit
  c := commitment
  dummy := false
  verify := authentication
  phi := predicateRule
  core := coreAlg
  plugins := extraAlg

theorem core_laws :
    Laws (coreSystem commitment authentication coreAlg)
      (allPrograms CoreInput (AuthWitness Bool Unit Unit 1 1)) 0 0 := by
  refine laws (credential commitment authentication) coreRead ?_
  intro u x w h
  have E : coreRead u x = w := by
    refine Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _)
    change flip u (x.context.2 0) = w.1 i
    rw [h.2.2 0,Subsingleton.elim (x.committed 0) i]
    exact decode _ _
  rw [E]
  exact h

theorem extra_laws (j : Fin 1) :
    Laws (pluginSystems desc.c desc.phi desc.plugins j)
      (allPrograms Extra (EvidenceAt Bool Unit Unit 1)) 0 0 := by
  refine laws (predicate desc.c desc.phi j) readExtra ?_
  intro u x w h
  have E : readExtra u x = w := by
    refine Prod.ext (funext fun i => Prod.ext ?_ (Subsingleton.elim _ _)) (Subsingleton.elim _ _)
    change flip u (x.selected i) = (w.1 i).1
    rw [h.1 i]
    exact decode _ _
  rw [E]
  exact h

def item : Issue.Stmt desc where
  context := ()
  disclosed := []
  committed := id
  pick _ := id
  input _ _ := true
  unique := Function.injective_id
  distinct := List.nodup_nil
  disjoint := by simp
  subset _ := Function.injective_id

def witness (b : Bool) : Visible.Witness desc := (fun _ => b,(),fun _ => ())

theorem valid (b : Bool) : desc.task.relation () (item,()) (witness b) := by
  refine ⟨trivial,?_,?_⟩
  · intro j h
    exact False.elim (List.not_mem_nil h)
  · intro j v _
    rfl

theorem separated :
    distance (desc.protocol.honest () (item,()) (witness false))
      (desc.protocol.honest () (item,()) (witness true)) = 1 := by
  let : MeasurableSpace (Visible.Full desc) := ⊤
  refine le_antisymm (measureETVDist_le_one _ _) ?_
  exact gap.symm.trans_le
    (Visible.distinguish desc item () (witness false) (0 : Fin 1) (witness true))

theorem noSimulator (sim : ProbComp (Visible.Full desc)) (δ : ℝ≥0∞)
    (ok : ∀ b, distance (desc.protocol.honest () (item,()) (witness b)) sim ≤ δ) :
    1 ≤ 2 * δ := by
  let : MeasurableSpace (Visible.Full desc) := ⊤
  rw [← separated,two_mul]
  exact (measureETVDist_triangle _ sim _).trans
    (add_le_add (ok false) ((measureETVDist_comm _ _).trans_le (ok true)))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample
