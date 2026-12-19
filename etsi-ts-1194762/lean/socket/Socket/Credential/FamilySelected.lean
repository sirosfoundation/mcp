-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyAssembly

/-! Selection and attachment for programmable reader classes. No
privacy or honest simulation is needed in this result. The ordered
map can omit or repeat a native rule. Only rules actually used need
to establish knowledge. The two projections are separate premises. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue Exchange.Family
set_option maxHeartbeats 2400000
attribute [local instance] Description.msgEq

variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
open Exchange
local notation "D" => (select d ρ)
variable (k : Exchange.Core (select d ρ))
local notation "new" => (Exchange.install D k)
open Exchange.Relay
variable (base : RulesFor d) (a : PrefixView.CoreRules (Exchange.install (select d ρ) k))
    (permit : Permitted d) (α β : ℝ≥0∞) (ε : Fin d.P → ℝ≥0∞)

local notation "active" => (Exchange.Family.assembled D (rules d ρ base))
local notation "risk" => (∑ j, ε (ρ j))

theorem selectedOnly (native : ∀ j, j ∈ Set.range ρ →
    (challenge d j).Knowledge (pure ()) (base j) (ε j)) :
    (openedGame D).Knowledge (pure ()) active risk :=
  certify D (rules d ρ base) (ε ∘ ρ) (fun j => native (ρ j) ⟨j,rfl⟩)

theorem attach (target : PublicRules new) (i : Issue.Issuer new)
    (w : Issue.Wallet new i) (v : PrefixView.Exposure new i w) (read : Join.Policy new)
    (presentation : ∀ T (p : Writer new T), target.prover T p →
      Closed new p a active permit (acceptPublic new target))
    (issuance : Closed new (PrefixView.client new i w v) a active permit read)
    (core : (cd new).Knowledge (pure ()) a α)
    (predicates : ∀ j, j ∈ Set.range ρ →
      (challenge d j).Knowledge (pure ()) (base j) (ε j))
    (safe : Composite.Secure d.c permit β)
    (s : ℕ) (cap : ∀ pk h, IsQueryBoundP (w.before pk h) (fun u => u.isRight = true) s) :
    let err := α + (risk + β)
    (new).task.Knowledge (pure ()) target err ∧
      ∃ e : Exchange.Relay.Reader new v.Seed, read _ (PrefixView.client new i w v) e ∧
        Join.Logged new i w err s (PrefixView.reader new i w v e) := by
  have H := selectedOnly d ρ base ε predicates
  exact ⟨replaceKnowledge D active permit α _ β k a target presentation core H safe,
    substituteIssued D active permit α _ β k i w v a read issuance core H safe s cap⟩


/-- Only the prices are compared. Client eligibility and admissions
for the two installations must still be established separately. -/
theorem equalAllowances (δ ν : Fin d.P → ℝ≥0∞) (c f g : ℝ≥0∞)
    {m : ℕ} (τ : Fin m → Fin d.P) (e : Fin n ≃ Fin m)
    (same : ∀ i, ρ i = τ (e i)) :
    (c + ∑ j, ν (ρ j)) = (c + ∑ j, ν (τ j)) ∧
    (α + risk + β) = (α + (∑ j, ε (τ j)) + β) ∧
    (α + risk + β + f) = (α + (∑ j, ε (τ j)) + β + f) ∧
    (g + ∑ j, δ (ρ j)) = (g + ∑ j, δ (τ j)) := by
  rw [sameCost d ρ ν τ e same,sameCost d ρ ε τ e same,sameCost d ρ δ τ e same]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
