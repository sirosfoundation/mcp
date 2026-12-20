-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyAttachOnce
import Socket.Credential.MatrixOrder

/-! Selection is valid for a library of independently qualified methods.
Every occurrence is charged. A joint-only certificate is intentionally
insufficient for this construction. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue Exchange.Family
set_option maxHeartbeats 2400000
attribute [local instance] Description.msgEq

variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
def select : Description where
  F := d.F
  R := d.R
  U := d.U
  G := d.G
  Context := d.Context
  L := d.L
  P := n
  N := d.N
  width i := d.width (ρ i)
  Public i := d.Public (ρ i)
  Aux i := d.Aux (ρ i)
  PK := d.PK
  A := d.A
  S₀ := d.S₀
  Y₀ := d.Y₀
  S i := d.S (ρ i)
  Y i := d.Y (ρ i)
  c := d.c
  dummy := d.dummy
  verify := d.verify
  phi i := d.phi (ρ i)
  core := d.core
  plugins i := d.plugins (ρ i)

local notation "D" => (select d ρ)
variable (a : RulesFor d) (ε : Fin d.P → ℝ≥0∞)
def rules : RulesFor D := fun j => a (ρ j)

theorem members (lib : PredicateKnowledge d a ε) :
    PredicateKnowledge D (rules d ρ a) (ε ∘ ρ) := fun j => lib (ρ j)

theorem family (lib : PredicateKnowledge d a ε) :
    (openedGame D).Knowledge (pure ()) (Exchange.Family.assembled D (rules d ρ a)) (∑ j, ε (ρ j)) :=
  certify D (rules d ρ a) (ε ∘ ρ) (members d ρ a ε lib)

/-- Omitting entries cannot increase the sum of retained member allowances. -/
theorem subset (inj : Function.Injective ρ) :
    (∑ j, ε (ρ j)) ≤ ∑ j, ε j := by
  rw [← Finset.sum_image (f := ε) (show Set.InjOn ρ (↑(Finset.univ : Finset (Fin n))) from inj.injOn)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem permutation (π : Equiv.Perm (Fin d.P)) (lib : PredicateKnowledge d a ε) :
    (openedGame (Order.reindex d π)).Knowledge (pure ())
      (Exchange.Family.assembled (Order.reindex d π) (rules d π a)) (∑ j, ε j) := by
  have E := family d π a ε lib
  rw [Equiv.sum_comp π ε] at E
  exact E

theorem sameCost {m : ℕ} (τ : Fin m → Fin d.P) (e : Fin n ≃ Fin m)
    (same : ∀ i, ρ i = τ (e i)) :
    (∑ j, ε (ρ j)) = ∑ j, ε (τ j) := by
  simp_rw [same]
  exact Equiv.sum_comp e (fun j => ε (τ j))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
