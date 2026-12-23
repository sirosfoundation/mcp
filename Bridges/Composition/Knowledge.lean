-- SPDX-License-Identifier: Apache-2.0
import Bridges.Composition.Clients

/-! Initial composition on the public and actual issuer programs.
Use one local challenge for each selected occurrence. -/

namespace Bridges.Finite
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq Point.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
noncomputable section

variable (d : Description)
    (a : PrefixView.CoreRules d) (u : RulesFor d)
    (permit : Family.Permitted d)
    (α : ℝ≥0∞) (ε : Fin d.P → ℝ≥0∞)

local notation "rules" => (Modular.combine a u)
local notation "errors" => (Fin.cons (α := fun _ => ℝ≥0∞) α ε)
local notation "amount" => (α + ∑ j, ε j)

variable (auth : (method (coreSystem d.c d.verify d.core) a).game.Knowledge α)
    (each : ∀ j, (method (pluginSystems d.c d.phi d.plugins j) (u j)).game.Knowledge (ε j))
    (β : ℝ≥0∞) (secure : (Bridges.binding d permit).Secure β)

include auth each in
theorem projectedKnowledge : ∀ i, (games d rules i).Knowledge (errors i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact auth
  | succ j => exact each j

include auth each secure in
theorem publicKnowledge (target : Exchange.PublicRules d)
    (closed : Composite.Closed d.point.whole d.c (links d.c d.verify d.phi d.core d.plugins)
      rules (internal d.c d.verify d.phi d.core d.plugins target) permit) :
    (game d.task (pure ()) target).Knowledge (amount + β) := by
  have H := Proofs.Composition.knowledge _ (publicSound d rules permit target closed)
    (projectedKnowledge d a u α ε auth each) secure
  erw [Fin.sum_univ_succ errors] at H
  exact H

include auth each secure in
theorem issuedKnowledge (i : Issue.Issuer d) (w : Issue.Wallet d i)
    (v : PrefixView.Exposure d i w)
    (closed : PrefixView.Closed d i w v rules permit) (s : ℕ)
    (cap : (live d i w).calls s) :
    ∃ r : PrefixView.Listeners d i w v,
      PrefixView.admissible d i w v rules r ∧
      (live d i w).Logged (amount + β) s (PrefixView.joint d i w v r) := by
  have H := Proofs.Composition.issuance _ (issuedSound d rules permit i w v closed)
    (projectedKnowledge d a u α ε auth each) secure cap
  erw [Fin.sum_univ_succ errors] at H
  exact H
end
end Bridges.Finite
