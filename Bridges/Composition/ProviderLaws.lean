-- SPDX-License-Identifier: Apache-2.0
import Bridges.ExistingDefinitions.Providers

/-! A provider can check the local contract in either language when
every input has a section. The lowered policy is part of the statement. -/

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

variable {U S X Z Y W T : Type}

def liftInput (back : X → Z) (p : Spec.Prover U S X Y T) :
    Individual.Prover Unit S (U × Z) Y T where
  coins := p.coins
  choose _ s t :=
    let v := p.choose s t
    ((v.1.1,back v.1.2),v.2)

theorem lower_lift (input : Z → X) (back : X → Z) (right : Function.RightInverse back input)
    (p : Spec.Prover U S X Y T) : lower input (liftInput back p) = p := by
  cases p
  simp only [lower,liftInput,right _]

theorem localLaws_iff (input : Z → X) (back : X → Z) (right : Function.RightInverse back input)
    (m : Spec.Method U S X Y W) (rel : U → X → W → Prop) (a : Spec.Policy U S X Y W)
    (ε δ : ℝ≥0∞) :
    (m.system rel a).Laws ε δ ↔
      Laws ((algorithms input m).forRelation (fun u z => rel u (input z)))
        (policy input a) ε δ := by
  refine ⟨localLaws input m rel a ε δ,?_⟩
  rintro ⟨complete,knowledge,priv⟩
  refine ⟨?_,?_,?_⟩
  · intro u x w ok
    rw [← right x] at ok ⊢
    exact complete u (back x) w ok
  · intro T p ok
    let q := liftInput back p
    have round : lower input q = p := lower_lift input back right p
    have valid : a.client T (lower input q) := round.symm ▸ ok
    obtain ⟨e,permitted,loss⟩ := knowledge T q valid
    refine ⟨e (),?_,?_⟩
    · change a.reader T p (e ())
      rw [← round]
      exact permitted
    · change (m.game rel a).loss T p (e ()) ≤ ε
      rw [← round]
      exact loss
  · intro u x w ok
    rw [← right x] at ok ⊢
    exact priv u (back x) w ok

variable {F R G PK Context V : Type} {L N P k : ℕ}
    (c : Spec.Commitment F R U G) (a : Spec.Core F R U G Context L N)
    (f : Spec.Family F R U G Context L N P) (dummy : F) [DecidableEq F]

local notation "D" => (description c a f dummy)

theorem head_iff (p : Spec.Policy U a.Setup (Spec.CoreInput F G Context a.Key L N) a.Proof
    (Spec.CredentialWitness F a.Auth R L N)) (ε δ : ℝ≥0∞) :
    (a.system c p).Laws ε δ ↔
    Laws (coreSystem (D).c (D).verify (D).core) (policy CD p) ε δ :=
  localLaws_iff CD (fun x => ⟨x.issuer,x.disclosed,x.committed,x.context⟩)
    (fun _ => rfl) a.method (Spec.Authenticates c a.verify) p ε δ

theorem member_iff (p : f.Policies) (j : Fin P) (ε δ : ℝ≥0∞) :
    (f.member c p j).Laws ε δ ↔
    Laws (pluginSystems (D).c (D).phi (D).plugins j) (policy slot (p j)) ε δ :=
  localLaws_iff slot (fun x => ⟨x.positions,x.selected,x.input,x.context⟩)
    (fun _ => rfl) (f.method j) (f.localRelation c j) (p j) ε δ

end
end Bridges.Providers
