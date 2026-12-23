import Bridges.StatementCorrespondence.ProviderUse

namespace Bridges.ProviderAudit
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

open Providers

variable {F R U G Context T : Type} {L N P : ℕ}
    (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

local notation "D" => (description c a f dummy)

variable (k : Spec.Core F R U G Context L N) (p : f.Rules)
    (x : Spec.Policy U k.Setup (Spec.CoreInput F G Context k.Key L N) k.Proof
        (Spec.CredentialWitness F k.Auth R L N))
    (permit : Composite.BindingProgram U F R → Prop) (α η β : ℝ≥0∞)
local notation "K" => (change D k)
local notation "new" => (install D K)
local notation "pol" => (familyPolicy c a f dummy p)
local notation "cdPol" => (policy CD x)

/-- Only the knowledge part of the local specification is needed. -/
example (out : Join.Policy new) (q : Writer new T)
    (closed : Family.Closed new q cdPol pol permit out)
    (auth : (k.system c x).game.Knowledge α)
    (qualified : (f.joint c p).Knowledge η)
    (secure : (c.binding permit).Secure β) :
    (openedGame new (fun _ _ => True) out).Returns q (α + (η + β)) := by
  refine installJoint c a f dummy k p permit cdPol out q α η β closed ?_ qualified secure
  intro V client eligible
  obtain ⟨e,allowed,bound⟩ := auth V (lower CD client) eligible
  exact ⟨fun _ => e,allowed,bound⟩

/-- Issue on the replacement only. Distinct from public closure. -/
example (i : Issue.Issuer new) (w : Issue.Wallet new i) (v : PrefixView.Exposure new i w)
    (out : Join.Policy new) (s : ℕ)
    (closed : Family.Closed new (PrefixView.client new i w v) cdPol pol permit out)
    (auth : (k.system c x).game.Knowledge α)
    (qualified : (f.joint c p).Knowledge η)
    (secure : (c.binding permit).Secure β)
    (cap : (live new i w).calls s) :
    (issuedClient new i w v out).Logged (α + (η + β)) s := by
  refine CoreChange.issued D K pol permit α η β i w v cdPol out s
    ((Replacement.eligible new cdPol pol permit (fun _ _ => True) out _).mpr closed) ?_
    ((joint_iff c a f dummy p η).mp qualified) ((binding_iff c permit β).mp secure) cap
  intro V client eligible
  obtain ⟨e,allowed,bound⟩ := auth V (lower CD client) eligible
  exact ⟨fun _ => e,allowed,bound⟩

end
end Bridges.ProviderAudit
