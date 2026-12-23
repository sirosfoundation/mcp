import Bridges.ExistingDefinitions.Issuance
import Proofs.Recovery.Routes

namespace Bridges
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

variable (d : Description) (target : PublicRules d)
abbrev stronger := openedGame d target.prover (Family.acceptPublic d target)

def eraseOpening : Spec.Forget (game d.task (pure ()) target) (stronger d target) where
  lift _ := id
  erase _ := Relay.forget d

theorem eraseSound : (eraseOpening d target).Sound :=
  fun _ q e ok => ⟨ok,Relay.forget_error d q e⟩

variable (i : Issue.Issuer d) (w : Issue.Wallet d i) (v : PrefixView.Exposure d i w)
    (readers : Join.Policy d)

def routes {L R : Spec.Game} {B : Spec.Binding}
    (j : Spec.Installation L R (stronger d target) B)
    (k : Spec.Installation L R (openedGame d (fun _ _ => True) readers) B) :
    Spec.Routes L R B where
  publicGame := game d.task (pure ()) target
  opened := stronger d target
  pregame := openedGame d (fun _ _ => True) readers
  present := j
  issued := k
  forget := eraseOpening d target
  issuer := live d i w
  prefixClient := issuedClient d i w v readers

theorem routesSound {L R : Spec.Game} {B : Spec.Binding}
    (j : Spec.Installation L R (stronger d target) B)
    (k : Spec.Installation L R (openedGame d (fun _ _ => True) readers) B)
    (c : j.cmp.Sound) (jp : j.Aligned) (c' : k.cmp.Sound) (kp : k.Aligned) :
    (routes d target i w v readers j k).Sound :=
  ⟨c,jp,eraseSound d target,c',kp,faithfulReader d i w v readers,accounting d i w⟩

end
end Bridges
