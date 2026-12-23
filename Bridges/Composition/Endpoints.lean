-- Original statement from FamilyAssembly. See NOTICE for the original copyright.
-- SPDX-License-Identifier: Apache-2.0
import Bridges.Composition.Assembly
import Bridges.StatementCorrespondence.ProviderUse
import Lean

/-! The selected system and the identity selection for providers.
The audit compares each statement directly with its historical type. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection
open Independent OracleComp OracleSpec ENNReal MeasureTheory Issue Exchange.Family
set_option maxHeartbeats 3600000
attribute [local instance] Description.msgEq

variable (d : Description) {n : ℕ} (ρ : Fin n → Fin d.P)
open Exchange
local notation "D" => (select d ρ)
variable (k : Exchange.Core (select d ρ))
local notation "new" => (Exchange.install D k)
variable (scheme : Issue.Issuer (Exchange.install (select d ρ) k))
    (p : Issue.Wallet (Exchange.install (select d ρ) k) scheme)
    (b : Issue.Early (Exchange.install (select d ρ) k) scheme p)
    (a : PrefixView.CoreRules (Exchange.install (select d ρ) k))
    (u : RulesFor d)
    (joint : PublicRules (Exchange.install (select d ρ) k))
    (permitted : Composite.BindingProgram d.U d.F d.R → Prop)

local notation "bare" => (coreSystem d.c k.verify k.prove)
local notation "modules" => (pluginSystems d.c d.phi d.plugins)
local notation "protocol" => (system d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "installed" => (links d.c k.verify (Description.phi D) k.prove (Description.plugins D))
local notation "translated" => (internal d.c k.verify (Description.phi D) k.prove (Description.plugins D) joint)
local notation "prefix" => (PrefixView.early new scheme p b)

theorem assembleGeneric (α δ₀ : ℝ≥0∞) (ε δ : Fin d.P → ℝ≥0∞) (β : ℝ≥0∞)
    (coreProof : Laws bare a α δ₀)
    (plugins : ∀ j, j ∈ Set.range ρ → Laws (modules j) (u j) (ε j) (δ j))
    (closed : Composite.Closed protocol d.c installed (combine a (rules d ρ u)) translated permitted)
    (issued : PrefixView.Closed new scheme p prefix (combine a (rules d ρ u)) permitted)
    (hide : d.c.PublicHiding)
    (secure : Composite.Secure d.c permitted β)
    (s : ℕ)
    (calls : ∀ pk h, IsQueryBoundP (p.before pk h) (fun x => x.isRight = true) s) :
    (new).protocol.Complete ∧
    (new).task.Knowledge (pure ()) joint (α + (∑ j, ε (ρ j)) + β) ∧
    (new).protocol.Private (δ₀ + ∑ j, δ (ρ j)) ∧
    ∃ e : PrefixView.Reader new scheme p,
      (Prod.fst <$> PrefixView.audit new scheme p e =ᵈ Issue.play new scheme p) ∧
      Issue.win new scheme p ≤ PrefixView.failure new scheme p e ∧
      PrefixView.failure new scheme p e ≤
        α + (∑ j, ε (ρ j)) + β + Issue.advantage new scheme p (PrefixView.core new scheme p e) ∧
      ∀ pk, IsQueryBoundP (Issue.forger new scheme p (PrefixView.core new scheme p e) pk)
        (fun x => x.isRight = true) s :=
  Bridges.Finite.assemble d ρ k scheme p b a u joint permitted α δ₀ ε δ β s
    ((Bridges.provider_iff bare a α δ₀).mpr coreProof)
    (fun j hj => (Bridges.provider_iff (modules j) (u j) _ _).mpr (plugins j hj))
    ((Bridges.Composition.public_iff d ρ k scheme p b a u joint permitted).mpr closed)
    ((Bridges.Composition.issuance_iff d ρ k scheme p b a u joint permitted).mpr issued)
    hide secure calls

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Selection

namespace Bridges.Providers
open OracleComp OracleSpec ENNReal MeasureTheory
open Socket.Credential Socket.Credential.Disclosure.Abstract
open Socket.Credential.Disclosure.Abstract.Selected.Side
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed
open Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange
open Independent Issue Exchange.Relay
attribute [local instance] Description.msgEq
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
/-- Take the historical signature literally, including the private
binder names Lean gives the instance and notation. Only the type
is read here. The kernel checks the new proof independently. -/
theorem installGeneric :
    by_elab return (← Lean.getConstInfo ``Bridges.Providers.installMembers).type := by
  intro F R U G Context L N P c a f dummy dec i w b coreRules p target permit
    α δ₀ ε δ β s auth members presentation issuance hidden secure cap
  let D := description c a f dummy
  let idSlots : Fin P → Fin P := id
  let self := change (Selection.select D idSlots) a
  let cdRules := policy CD coreRules
  let parts : RulesFor D := fun j => policy slot (p j)
  obtain ⟨complete,knowledge,privacy,logged⟩ :=
    Finite.assemble D idSlots self i w b cdRules parts target permit α δ₀ ε δ β s
      ((provider_iff (coreSystem (D).c (D).verify (D).core) cdRules α δ₀).mpr
        (head c a f dummy coreRules α δ₀ auth))
      (fun j _ => (provider_iff (pluginSystems (D).c (D).phi (D).plugins j)
        (policy slot (p j)) (ε j) (δ j)).mpr (member c a f dummy p j _ _ (members j)))
      presentation issuance ((hiding_iff c).mp hidden) ((binding_iff c permit β).mp secure) cap
  exact ⟨(complete_iff c a f dummy).mpr complete,knowledge,
    (private_iff c a f dummy _).mpr privacy,logged⟩

end Bridges.Providers
