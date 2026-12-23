import Bridges.StatementCorrespondence.Replacement
import Bridges.ExistingDefinitions.Routes

namespace Bridges.Replacement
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

variable (d : Description) (a : PrefixView.CoreRules d) (b : Family.Admissible d)
    (permit : Family.Permitted d) (target : PublicRules d) (i : Issue.Issuer d)
    (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w) (keep : Join.Policy d)

def pair : Spec.Routes (coreGame d a) (familyGame d b) (binding d permit) :=
  routes d target i w v keep
    (link d a b permit target.prover (Family.acceptPublic d target))
    (link d a b permit (fun _ _ => True) keep)

local notation "both" => (pair d a b permit target i w v keep)

theorem justified : (both).Sound :=
  routesSound d target i w v keep _ _ (sound d) (aligned d _ _ _ _ _)
    (sound d) (aligned d _ _ _ _ _)

theorem public_iff : (both).PublicClosed ↔
    ∀ T (q : Writer d T), target.prover T q →
      Family.Closed d q a b permit (Family.acceptPublic d target) := by
  let h := fun T (q : Writer d T) =>
    eligible d a b permit target.prover (Family.acceptPublic d target) q
  exact ⟨fun f T q ok => (h T q).mp (f T q ok),fun f T q ok => (h T q).mpr (f T q ok)⟩

theorem issuance_iff : (both).IssuedClosed ↔
    Family.Closed d (PrefixView.client d i w v) a b permit keep :=
  eligible d a b permit (fun _ _ => True) keep _

end
end Bridges.Replacement
