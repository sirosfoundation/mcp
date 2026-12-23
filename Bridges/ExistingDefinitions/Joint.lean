import Spec.Predicate.Joint
import Bridges.ExistingDefinitions.Providers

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

theorem samples_eq {n : ℕ} {Y : Fin n → Type} (p : ∀ i, ProbComp (Y i)) :
    Spec.samples p = Independent.packages p := by
  induction n with
  | zero => rw [Independent.packages]; rfl
  | succ n ih =>
    rw [Independent.packages,← ih]
    rfl

variable {F R U G Context T : Type} {L N P : ℕ}
    (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

local notation "D" => (description c a f dummy)

def unpack (z : Stmt D) : Spec.Request f :=
  ⟨z.context,z.disclosed,z.committed,z.pick,z.input,z.unique,z.distinct,z.disjoint,z.subset⟩

abbrev JointClient (T : Type) := Spec.Prover U f.Parameters f.Statement f.Packet T

def toFamily (p : Family.Clients D T) : JointClient f T where
  coins := p.coins
  choose h t :=
    let v := p.choose () h t
    ((v.1.1,unpack c a f dummy v.1.2.1,v.1.2.2),v.2)

def fromFamily (p : JointClient f T) : Family.Clients D T where
  coins := p.coins
  choose _ h t :=
    let v := p.choose h t
    ((v.1.1,statement c a f dummy v.1.2.1,v.1.2.2),v.2)

variable (rules : f.Rules)

def familyPolicy : Family.Admissible D where
  prover _ p := rules.client _ (toFamily c a f dummy p)
  reader _ p e := rules.reader _ (toFamily c a f dummy p) (e ())

theorem common_eq : f.setup c = common D := by
  unfold Spec.Family.setup common
  simp only [samples_eq]
  rfl

theorem jointLoss (p : Family.Clients D T) (e : Family.Extract D T) :
    (f.joint c rules).loss T (toFamily c a f dummy p) (e ()) =
      (Family.openedGame D).error (pure ()) p e := by
  simp only [Spec.Family.joint,Spec.Family.trial,common_eq c a f dummy]
  rfl

theorem joint_iff (ε : ℝ≥0∞) :
    (f.joint c rules).Knowledge ε ↔
      (Family.openedGame D).Knowledge (pure ()) (familyPolicy c a f dummy rules) ε := by
  constructor
  · intro h T p hp
    obtain ⟨e,permitted,loss⟩ := h T (toFamily c a f dummy p) hp
    exact ⟨fun _ => e,permitted,
      (jointLoss c a f dummy rules p (fun _ => e)).symm.trans_le loss⟩
  · intro h T q hq
    let p := fromFamily c a f dummy q
    obtain ⟨e,permitted,loss⟩ := h T p hq
    exact ⟨e (),permitted,(jointLoss c a f dummy rules p e).trans_le loss⟩

end
end Bridges.Providers
