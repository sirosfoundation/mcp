import Bridges.ExistingDefinitions.Algorithms
import Bridges.StatementCorrespondence.Composition
import Bridges.StatementCorrespondence.ReplaceCore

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
noncomputable section

variable {F R U G Context T : Type} {L N P : ℕ}
    (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

local notation "D" => (description c a f dummy)

local notation "idSlots" => (id : Fin P → Fin P)
local notation "self" => (change (Selection.select D idSlots) a)

section
variable (i : Issue.Issuer (description c a f dummy)) (w : Issue.Wallet (description c a f dummy) i)
    (b : Issue.Early (description c a f dummy) i w)
    (coreRules : Spec.Policy U a.Setup (Spec.CoreInput F G Context a.Key L N) a.Proof
      (Spec.CredentialWitness F a.Auth R L N))
    (p : f.Policies) (target : PublicRules (description c a f dummy))
    (permit : Composite.BindingProgram U F R → Prop)

local notation "cdRules" => (policy CD coreRules)
local notation "parts" => (fun j => policy slot (p j))
local notation "sys" => (Composition.instanceData D idSlots self i w b cdRules parts target permit)
local notation "V" => (Spec.Presentation.view c a f dummy)

/-- Local proofs stated solely over Spec suffice once the installer has
established the two closures for these programs and the signing budget. -/
theorem installMembers (α δ₀ : ℝ≥0∞) (ε δ : Fin P → ℝ≥0∞) (β : ℝ≥0∞) (s : ℕ)
    (auth : (a.system c coreRules).Laws α δ₀)
    (members : ∀ j, (f.member c p j).Laws (ε j) (δ j))
    (presentation : (sys).presentation.Closed) (issuance : (sys).issuance.Closed)
    (hidden : c.PublicHiding) (secure : (c.binding permit).Secure β)
    (cap : (live D i w).calls s) :
    (V).Complete ∧ (game (D).task (pure ()) target).Knowledge (α + (∑ j, ε j) + β) ∧
    (V).Private (δ₀ + ∑ j, δ j) ∧ ∃ e, (live D i w).Recorded (α + (∑ j, ε j) + β) s e := by
  obtain ⟨complete,knowledge,privacy,logged⟩ :=
    Composition.assemble D idSlots self i w b cdRules parts target permit α δ₀ ε δ β s
      ((provider_iff (coreSystem (D).c (D).verify (D).core) cdRules α δ₀).mpr
        (head c a f dummy coreRules α δ₀ auth))
      (fun j _ => (provider_iff (pluginSystems (D).c (D).phi (D).plugins j)
        (policy slot (p j)) (ε j) (δ j)).mpr (member c a f dummy p j _ _ (members j)))
      presentation issuance ((hiding_iff c).mp hidden) ((binding_iff c permit β).mp secure) cap
  exact ⟨(complete_iff c a f dummy).mpr complete,knowledge,
    (private_iff c a f dummy _).mpr privacy,logged⟩
end

section
variable (k : Spec.Core F R U G Context L N) (p : f.Rules)
    (permit : Composite.BindingProgram U F R → Prop)
local notation "K" => (change D k)
local notation "new" => (install D K)
local notation "pol" => (familyPolicy c a f dummy p)

/-- A reader proved against the whole predicate-only game is directly
usable under a different issuer, credential type and core method. -/
theorem installJoint (x : PrefixView.CoreRules new) (out : Join.Policy new)
    (q : Writer new T) (α η β : ℝ≥0∞)
    (closed : Family.Closed new q x pol permit out)
    (auth : (coreGame new x).Knowledge α)
    (qualified : (f.joint c p).Knowledge η)
    (secure : (c.binding permit).Secure β) :
    (openedGame new (fun _ _ => True) out).Returns q (α + (η + β)) :=
  Replacement.replacement D pol permit K x out q α η β closed auth
    ((joint_iff c a f dummy p η).mp qualified) ((binding_iff c permit β).mp secure)
end
end
end Bridges.Providers
