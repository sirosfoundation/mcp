-- SPDX-License-Identifier: Apache-2.0
import Proofs.Composition.Completeness
import Proofs.Composition.Privacy
import Bridges.ExistingDefinitions.Algorithms

/-! Copy the raw typed fields back to the independent language. No setup,
witness, disclosure or predicate input is replaced. -/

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

def commitment : Spec.Commitment d.F d.R d.U d.G :=
  ⟨d.c.setup,d.c.coins,d.c.apply,d.c.dummy⟩

def credentialInput (x : Spec.CoreInput d.F d.G d.Context d.PK d.L d.N) :
    CoreStatement d.F d.G d.Context d.PK d.L d.N :=
  ⟨x.issuer,x.disclosed,x.committed,x.context⟩

def predicateInput (j : Fin d.P)
    (x : Spec.PredicateInput d.G d.Context (d.Public j) d.L d.N (d.width j)) :
    PredicateStatement d.G d.Context (d.Public j) d.L d.N (d.width j) :=
  ⟨x.positions,x.selected,x.input,x.context⟩

def translate {U S X Z Y W : Type} (rev : X → Z) (m : Algorithms U S Z Y W) :
    Spec.Method U S X Y W :=
  ⟨m.setup,fun u h x => m.check u h (rev x),fun h u x => m.prove h u (rev x),
    m.simulated,fun h u x => m.simulate h u (rev x)⟩

def credential : Spec.Core d.F d.R d.U d.G d.Context d.L d.N :=
  ⟨d.PK,d.A,d.S₀,d.Y₀,d.verify,translate (credentialInput d) d.core⟩

def family : Spec.Family d.F d.R d.U d.G d.Context d.L d.N d.P :=
  ⟨d.width,d.Public,d.Aux,d.S,d.Y,d.phi,
    fun j => translate (predicateInput d j) (d.plugins j)⟩

local notation "c" => (commitment d)
local notation "a" => (credential d)
local notation "f" => (family d)
local notation "whole" => (Spec.Presentation.view c a f d.dummy)
local notation "h" => (coreSystem d.c d.verify d.core)
local notation "p" => (pluginSystems d.c d.phi d.plugins)

/-- No loss of fields in either raw statement conversion. -/
theorem roundtrip :
    Providers.description c a f d.dummy = d := rfl

theorem perfect (core : (h).proof.Complete) (each : ∀ j, (p j).proof.Complete) :
    d.protocol.Complete := by
  apply (Providers.complete_iff c a f d.dummy).mp
  apply Proofs.Composition.complete
  · exact fun u z w hz => core u (credentialInput d z) w hz
  · apply Proofs.Composition.familyComplete
    exact fun j u z w hz => each j u (predicateInput d j z) w hz

theorem failure (α : ℝ≥0∞) (ε : Fin d.P → ℝ≥0∞)
    (core : (h).proof.Failure α) (each : ∀ j, (p j).proof.Failure (ε j)) :
    d.protocol.Failure (α + ∑ j, ε j) := by
  apply (Providers.failure_iff c a f d.dummy _).mp
  apply Proofs.Composition.failure
  · exact fun u _ z w hz => core u (credentialInput d z) w hz
  · apply Proofs.Composition.familyFailure
    exact fun j u _ z w hz => each j u (predicateInput d j z) w hz

theorem privateView (α : ℝ≥0∞) (δ : Fin d.P → ℝ≥0∞)
    (core : (h).proof.Private α) (each : ∀ j, (p j).proof.Private (δ j))
    (hide : d.c.PublicHiding) : d.protocol.Private (α + ∑ j, δ j) := by
  apply (Providers.private_iff c a f d.dummy _).mp
  refine Proofs.Composition.privacy c a f d.dummy hide ?_ ?_
  · exact fun u _ z w hz => core u (credentialInput d z) w hz
  · apply Proofs.Composition.familyPrivacy
    exact fun j u _ z w hz => each j u (predicateInput d j z) w hz

end
end Bridges.Finite
