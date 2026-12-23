import Spec.Presentation.Recovery
import Socket.Credential.MatrixTarget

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

/-- Re-expose the exact public prover, tape and reader classes. -/
def game {U S X Y W : Type} (f : Individual.Task U S X Y W) (p : ProbComp U)
    (a : Individual.Admissible U S X Y W) : Spec.Game where
  Client := Individual.Prover U S X Y
  Reader := fun T => Individual.Extractor U S T W
  eligible := a.prover
  allowed := a.reader
  loss _ := f.error p

def view {U S X Y W : Type} {f : Individual.Task U S X Y W}
    (l : SystemProof f) : Spec.View where
  Common := U
  Statement := X
  Witness := W
  Output := S × Y
  valid := f.relation
  honest := l.honest
  simulate := l.fake
  accepts u x z := f.check u z.1 x z.2

def method {U S X Y W : Type} (m : Method U S X Y W) (a : Rules U S X Y W) :
    Spec.System := ⟨view m.proof, game (m.task.single m.setup) (pure ()) a⟩

theorem provider_iff {U S X Y W : Type} (m : Method U S X Y W) (a : Rules U S X Y W)
    (ε δ : ℝ≥0∞) : (method m a).Laws ε δ ↔ Laws m a ε δ :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.complete,h.knowledge,h.privateView⟩⟩

variable (d : Description)
abbrev Accept := ∀ T, Writer d T → Prop

def openedGame (adm : Accept d) (keep : Join.Policy d) : Spec.Game where
  Client := Writer d
  Reader := Relay.Reader d
  eligible := adm
  allowed := keep
  loss _ := Relay.fee d

def binding (permit : Family.Permitted d) : Spec.Binding where
  Client := Composite.BindingProgram d.U d.F d.R
  allowed := permit
  advantage r := Pr{let z ← Session.Visible.showWith d.c.setup r}[Win d.c z.1 z.2]

def coreGame (a : PrefixView.CoreRules d) := game (cd d) (pure ()) a
def familyGame (b : Family.Admissible d) := game (Family.openedGame d) (pure ()) b

theorem sameFamily (k : Core d) (b : Family.Admissible d) :
    familyGame (install d k) b = familyGame d b := rfl

theorem sameQualification (k : Core d) (b : Family.Admissible d) (ε : ℝ≥0∞) :
    (familyGame (install d k) b).Knowledge ε ↔
      (Family.openedGame d).Knowledge (pure ()) b ε :=
  Family.sameKnowledge d k b ε

end
end Bridges
