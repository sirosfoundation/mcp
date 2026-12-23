import Bridges.ExistingDefinitions.Comparison
import Socket.Credential.MatrixExtraRecovery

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
variable (d : Description) (e : Extra d)
local notation "D" => (Increment.install d e)

/-- Same retained opening, new reader, one scan of mismatches. -/
def plan : Plan D (PrefixView.Answer d) (Option (Reading d e)) where
  leftBad h o x := keptPass d e o.1.1 o.1.2 (h,o.2) ∧
    ¬ ∃ w, x = some w ∧ valid d (dropParams d e h) (dropPacket d e o) w
  rightBad h o y := extraPass d e o.1.1 (h,o.2) ∧
    ¬ ∃ r, y = some r ∧ (extraSystem d e).task.relation h.1
      (predicateInput o.1.1 (0 : Fin (d.P+1)) o.2.1) r
  combine _ x y := x.bind fun w => y.map (extendAnswer d e w)
  detect z x y := x.bind fun w => y.bind fun r => (addedClashes d e z w r).head?

theorem samePlan : plan d e = erase D (Increment.rule d e) := rfl
theorem sound : (Plan.casesOf D (plan d e)).Sound := erase_sound D (Increment.rule d e)

variable (adm : Accepts d) (keep : Join.Policy d)
    (a : ExtraRules d e) (permit : BindingClass d)
    (goal : Accept (Increment.install d e)) (out : Join.Policy (Increment.install d e))

def link : Spec.Installation (openedGame d adm keep) (game (nativeGame d e) (pure ()) a)
    (openedGame D goal out) (binding d permit) where
  cmp := Plan.casesOf D (plan d e)
  LSeed T := e.S × T
  RSeed T := Params d × T
  left _ := previous d e
  right _ := nextClient d e
  read _ p l r := Bridges.read D p (oldRead d e l) (nextRead d e r) (plan d e)
  report _ p l r := Bridges.report D p (oldRead d e l) (nextRead d e r) (plan d e)
  sample _ p l r := Bridges.sample D p (oldRead d e l) (nextRead d e r)

local notation "app" => (link d e adm keep a permit goal out)

theorem aligned : (app).Aligned := by
  intro T q l r
  have E := scores D q (oldRead d e l) (nextRead d e r) (Increment.rule d e)
  exact ⟨(retainedFee d e q l).symm.trans E.1, (nextFee d e q r).symm.trans E.2.1, E.2.2⟩

theorem eligible {T} (q : Writer D T) :
    (app).Closed q ↔ Eligible d e q adm keep a permit out :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.kept,h.added,h.binding,h.reader⟩⟩

end
end Bridges.Extend
