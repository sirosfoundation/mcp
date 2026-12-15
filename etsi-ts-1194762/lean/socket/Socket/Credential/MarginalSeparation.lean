-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MarginalPresentation
import Socket.Credential.TypedPublicComposition

/-! # All local guarantees and two global guarantees, but no privacy

There is no computational premise in this finite example. The example
separates hiding the marginal commitment from hiding it jointly with
parameters. Authentication is intentionally unrestricted. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Composite
attribute [local instance] Description.msgEq

def allJoint :
    Individual.Admissible Unit (Issue.Params desc) (Issue.Stmt desc × desc.PK)
      (Issue.Output desc) (Visible.Witness desc) where
  prover _ _ := True
  reader _ _ _ := True

local notation "sys" => (system desc.c desc.verify desc.phi desc.core desc.plugins)
local notation "ports" => (links desc.c desc.verify desc.phi desc.core desc.plugins)
local notation "internalForm" => (internal desc.c desc.verify desc.phi desc.core desc.plugins allJoint)

def rules : Issue.PrefixView.RulesAt desc := fun _ =>
  { prover := fun _ _ => True
    reader := fun _ _ _ => True }

theorem strong_binding : Composite.Secure desc.c (fun _ => True) 0 := by
  intro r _
  refine le_of_eq ((prEvent_eq_zero_iff _ _).mpr ?_)
  rintro z _ ⟨a,_,h⟩
  exact binding z.1 a h

theorem correct : desc.protocol.Complete := by
  refine perfect desc.c desc.verify desc.phi desc.core desc.plugins desc.dummy ?_
  refine Composite.complete sys desc.c ports desc.dummy ?_
  intro j
  cases j using Fin.cases with
  | zero => exact core_laws.complete
  | succ j => exact (extra_laws j).complete

theorem knowledge : desc.task.Knowledge (pure ()) allJoint 0 := by
  have H := Composite.knowledge sys desc.c ports rules internalForm 0 (fun _ => 0)
    ⟨fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩
    strong_binding
  have K : Composite.LocalGames sys desc.c ports rules (fun _ => 0) := by
    intro j
    cases j using Fin.cases with
    | zero => exact core_laws.knowledge
    | succ j => exact (extra_laws j).knowledge
  have R := H K
  simp only [Finset.sum_const_zero,add_zero] at R
  exact extract desc.c desc.verify desc.phi desc.core desc.plugins allJoint 0 R

theorem separation :
    (∀ b, (do let u ← commitment.setup
              commitment.apply u b <$> commitment.coins u) =ᵈ ($ᵗ Bool)) ∧
    (∀ u x, ¬ Binding commitment u x) ∧
    desc.protocol.Complete ∧ desc.task.Knowledge (pure ()) allJoint 0 ∧
    (∀ b, desc.task.relation () (item,()) (witness b)) ∧
    (∀ sim : ProbComp (Visible.Full desc), ∀ δ : ℝ≥0∞,
      (∀ b, distance (desc.protocol.honest () (item,()) (witness b)) sim ≤ δ) → 1 ≤ 2 * δ) :=
  ⟨marginal,binding,correct,knowledge,valid,noSimulator⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.MarginalExample
