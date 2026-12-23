import Bridges.ExistingDefinitions.Games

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

/-- Unbundled decision functions. No soundness proof is stored here. -/
structure Plan (d : Description) (X Y : Type) where
  leftBad : Params d → Relay.Packet d → X → Prop
  rightBad : Params d → Relay.Packet d → Y → Prop
  combine : Stmt d → X → Y → PrefixView.Answer d
  detect : Stmt d → X → Y → Option (OpeningPair d.F d.R)

variable (d : Description) {X Y : Type}
def Plan.casesOf (a : Plan d X Y) : Spec.Comparison where
  Original := Params d × Relay.Packet d
  Left := X
  Right := Y
  Answer := PrefixView.Answer d
  Report := Option (OpeningPair d.F d.R)
  combine z := a.combine z.2.1.1
  detect z := a.detect z.2.1.1
  miss z o := d.task.check () z.1 z.2.1 z.2.2 ∧ ¬ ∃ w, o = some w ∧ valid d z.1 z.2 w
  leftBad z := a.leftBad z.1 z.2
  rightBad z := a.rightBad z.1 z.2
  wins z := Win d.c z.1.1

def erase (j : Join.Rule d X Y) : Plan d X Y :=
  ⟨j.leftBad,j.rightBad,j.combine,j.detect⟩

theorem erase_sound (j : Join.Rule d X Y) : (Plan.casesOf d (erase d j)).Sound :=
  fun z l r h => j.sound z.1 z.2 l r h.1 h.2

variable {T : Type} (p : Writer d T) (l : Params d → T → ProbComp X)
    (r : Params d → T → ProbComp Y)
def sample := (fun z => ((z.1,p.choose () z.1 z.2.1),z.2.2)) <$>
  Join.run d p (Join.pair d l r)

def read (a : Plan d X Y) : Relay.Reader d T := fun h t =>
  (fun b => a.combine (p.choose () h t).1.1 b.1 b.2) <$> Join.pair d l r h t

def report (a : Plan d X Y) : Composite.BindingProgram d.U d.F d.R := fun u => do
  let s ← d.core.setup
  let ys ← packages (Y := d.S) (fun i => (d.plugins i).setup)
  let h := atCore d (u,ys) s
  let t ← p.coins
  let a' ← Join.pair d l r h t
  pure (a.detect (p.choose () h t).1.1 a'.1 a'.2)

/-- Equality of each of the four marginal scores, before a union bound. -/
theorem scores (j : Join.Rule d X Y) :
    let c := Plan.casesOf d (erase d j)
    let μ := sample d p l r
    Join.loss d p l j.leftBad = Pr{let z ← μ}[c.leftBad z.1 z.2.1] ∧
    Join.loss d p r j.rightBad = Pr{let z ← μ}[c.rightBad z.1 z.2.2] ∧
    Join.charge d j p l r = Pr{let z ← μ}[c.wins z.1 (c.detect z.1 z.2.1 z.2.2)] ∧
    Relay.fee d p (Join.reader d j p l r) =
      Pr{let z ← μ}[c.miss z.1 (c.combine z.1 z.2.1 z.2.2)] := by
  dsimp only [sample]
  refine ⟨?_,?_,?_,?_⟩
  · rw [Join.loss,← (Join.first d p l r).prEvent_eq,prEvent_map,prEvent_map]
    rfl
  · rw [Join.loss,← (Join.second d p l r).prEvent_eq,prEvent_map,prEvent_map]
    rfl
  · rw [Join.charge,← Join.bindingLaw,prEvent_map,prEvent_map]
    rfl
  · rw [Relay.fee,← Join.joinedLaw,prEvent_map,prEvent_map]
    rfl

end
end Bridges
