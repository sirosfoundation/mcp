import Bridges.StatementCorrespondence.Extend
import Bridges.ExistingDefinitions.Routes

namespace Bridges.Extend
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

open Increment
variable (d : Description) (e : Extra d) (adm : Accepts d) (keep : Join.Policy d)
    (a : ExtraRules d e) (permit : BindingClass d)
    (target : PublicRules (Increment.install d e)) (i : Issue.Issuer (Increment.install d e))
    (w : Issue.Wallet (Increment.install d e) i) (v : PrefixView.Exposure (Increment.install d e) i w)
    (readers : Join.Policy (Increment.install d e))
local notation "D" => (Increment.install d e)

def pair : Spec.Routes (openedGame d adm keep) (game (nativeGame d e) (pure ()) a)
    (binding d permit) :=
  routes D target i w v readers
    (link d e adm keep a permit target.prover (Family.acceptPublic D target))
    (link d e adm keep a permit (fun _ _ => True) readers)

local notation "both" => (pair d e adm keep a permit target i w v readers)

theorem justified : (both).Sound :=
  routesSound D target i w v readers _ _ (sound d e) (aligned d e _ _ _ _ _ _)
    (sound d e) (aligned d e _ _ _ _ _ _)

theorem public_iff : (both).PublicClosed ↔
    ∀ T (q : Writer D T), target.prover T q →
      Eligible d e q adm keep a permit (Family.acceptPublic D target) := by
  let h := fun T (q : Writer D T) =>
    eligible d e adm keep a permit target.prover (Family.acceptPublic D target) q
  exact ⟨fun f T q ok => (h T q).mp (f T q ok),fun f T q ok => (h T q).mpr (f T q ok)⟩

theorem issuance_iff : (both).IssuedClosed ↔
    Eligible d e (PrefixView.client D i w v) adm keep a permit readers :=
  eligible d e adm keep a permit (fun _ _ => True) readers _

end
end Bridges.Extend
