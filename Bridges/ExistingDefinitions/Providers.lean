import Spec.Predicate.Family
import Bridges.ExistingDefinitions.Games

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

/- A provider may supply its method and policy entirely in the independent
language. Convert statements before running any algorithm. No reader receives
data from an additional game. -/
variable {U S X Z Y W T : Type}
def algorithms (input : Z → X) (m : Spec.Method U S X Y W) : Algorithms U S Z Y W where
  setup := m.setup
  check u s z := m.check u s (input z)
  prove s u z := m.prove s u (input z)
  simulated := m.simulated
  simulate s u z := m.simulate s u (input z)

def lower (input : Z → X) (p : Individual.Prover Unit S (U × Z) Y T) :
    Spec.Prover U S X Y T where
  coins := p.coins
  choose s t :=
    let v := p.choose () s t
    ((v.1.1,input v.1.2),v.2)

def policy (input : Z → X) (a : Spec.Policy U S X Y W) : Rules U S Z Y W where
  prover _ p := a.client _ (lower input p)
  reader _ p e := a.reader _ (lower input p) (e ())

theorem localLaws (input : Z → X) (m : Spec.Method U S X Y W)
    (rel : U → X → W → Prop) (a : Spec.Policy U S X Y W)
    (ε δ : ℝ≥0∞) (h : (m.system rel a).Laws ε δ) :
    Laws ((algorithms input m).forRelation (fun u z => rel u (input z)))
      (policy input a) ε δ := by
  refine ⟨fun u z w hz => h.1 u (input z) w hz,?_,fun u z w hz => h.2.2 u (input z) w hz⟩
  intro T q ok
  obtain ⟨r,permitted,loss⟩ := h.2.1 _ (lower input q) ok
  exact ⟨fun _ => r,permitted,loss⟩

variable {F R G PK Context V : Type} {L N P k : ℕ}
def commit (c : Spec.Commitment F R U G) : Commitment F R U G :=
  ⟨c.setup,c.coins,c.apply,c.dummy⟩

theorem hiding_iff (c : Spec.Commitment F R U G) :
    c.PublicHiding ↔ (commit c).PublicHiding := Iff.rfl

theorem binding_iff (c : Spec.Commitment F R U G)
    (p : Composite.BindingProgram U F R → Prop) (β : ℝ≥0∞) :
    (c.binding p).Secure β ↔ Composite.Secure (commit c) p β := Iff.rfl

def CD (z : CoreStatement F G Context PK L N) : Spec.CoreInput F G Context PK L N :=
  ⟨z.issuer,z.disclosed,z.committed,z.context⟩
def slot (z : PredicateStatement G Context V L N k) : Spec.PredicateInput G Context V L N k :=
  ⟨z.positions,z.selected,z.input,z.context⟩

variable (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

def description : Description where
  F := F
  R := R
  U := U
  G := G
  PK := a.Key
  A := a.Auth
  Context := Context
  L := L
  N := N
  P := P
  width := f.width
  Public := f.Public
  Aux := f.Aux
  S₀ := a.Setup
  Y₀ := a.Proof
  S := f.Setup
  Y := f.Proof
  c := commit c
  dummy := dummy
  verify := a.verify
  phi := f.predicate
  core := algorithms CD a.method
  plugins j := algorithms slot (f.method j)

variable (d : Description)
def change (b : Spec.Core d.F d.R d.U d.G d.Context d.L d.N) : Core d where
  PK := b.Key
  A := b.Auth
  S := b.Setup
  Y := b.Proof
  verify := b.verify
  prove := algorithms CD b.method

local notation "D" => (description c a f dummy)

def statement (r : Spec.Request f) : Stmt D :=
  ⟨r.context,r.disclosed,r.committed,r.pick,r.input,r.unique,r.distinct,r.disjoint,r.subset⟩

theorem claim_iff (r : Spec.Request f) (pk : a.Key) (m : Fin L → F)
    (z : a.Auth) (aux : ∀ j, f.Aux j) :
    Spec.Claim f a r pk m z aux ↔
      (D).task.relation () (statement c a f dummy r,pk) (m,z,aux) := Iff.rfl

theorem head (p : Spec.Policy U a.Setup (Spec.CoreInput F G Context a.Key L N) a.Proof
    (Spec.CredentialWitness F a.Auth R L N)) (ε δ : ℝ≥0∞)
    (h : (a.system c p).Laws ε δ) :
    Laws (coreSystem (D).c (D).verify (D).core) (policy CD p) ε δ :=
  localLaws CD a.method (Spec.Authenticates c a.verify) p ε δ h

theorem member (p : f.Policies) (j : Fin P) (ε δ : ℝ≥0∞)
    (h : (f.member c p j).Laws ε δ) :
    Laws (pluginSystems (D).c (D).phi (D).plugins j) (policy slot (p j)) ε δ :=
  localLaws slot (f.method j) (f.localRelation c j) (p j) ε δ h

end
end Bridges.Providers
