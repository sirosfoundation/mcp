-- SPDX-License-Identifier: Apache-2.0
-- Sampling order follows IndependentProduct and MatrixFamilyGame.
import Spec.Predicate.Family

namespace Spec
open OracleComp OracleSpec ENNReal

/-- Independent samples in slot order, including the empty library. -/
noncomputable def samples {n : ℕ} {Y : Fin n → Type} :
    ((i : Fin n) → ProbComp (Y i)) → ProbComp ((i : Fin n) → Y i) :=
  Nat.rec (motive := fun m => ∀ {Z : Fin m → Type},
        ((i : Fin m) → ProbComp (Z i)) → ProbComp ((i : Fin m) → Z i))
    (fun {_} _ => pure fun i => Fin.elim0 i)
    (fun m rest {Z} k => do
      let a ← k 0
      Fin.cons (α := Z) a <$> rest (Z := fun i : Fin m => Z i.succ) (fun i => k i.succ)) n (Z := Y)

namespace Family
variable {F R U G Context : Type} {L N P : ℕ}
    (c : Commitment F R U G) (f : Family F R U G Context L N P)

abbrev Parameters := U × (∀ i, f.Setup i)
abbrev Statement := Request f × (Fin N → G)
abbrev Packet := ∀ j, f.Proof j
abbrev Witness := ∀ j, Evidence F R (f.Aux j) (f.width j)
abbrev Rules := Policy U f.Parameters f.Statement f.Packet f.Witness

noncomputable def setup : ProbComp f.Parameters := do
  let u ← c.setup
  let a ← samples (Y := f.Setup) (fun j => (f.method j).setup)
  pure (u,a)

def verifies (h : f.Parameters) (x : U × f.Statement) (y : f.Packet) : Prop :=
  x.1 = h.1 ∧ ∀ j, (f.method j).check h.1 (h.2 j)
    (Request.inputAt f x.2.1 x.2.2 j) (y j)

def reads (x : U × f.Statement) (r : f.Witness) : Prop :=
  ∀ j, f.localRelation c j x.1 (Request.inputAt f x.2.1 x.2.2 j) (r j)

noncomputable def trial {T : Type} (p : Prover U f.Parameters f.Statement f.Packet T)
    (e : Extract f.Parameters T f.Witness) :
    ProbComp (Unit × f.Parameters × T × Option f.Witness) := do
  let u ← pure ()
  let s ← f.setup c
  let t ← p.coins
  let w ← e s t
  pure (u,s,t,w)

/-- A family can qualify directly. This game contains no issuer, signature,
credential proof, signing oracle or appeal to an installed presentation. -/
noncomputable def joint (policy : f.Rules) : Game where
  Client := Prover U f.Parameters f.Statement f.Packet
  Reader := fun T => Extract f.Parameters T f.Witness
  eligible := policy.client
  allowed := policy.reader
  loss _ p e := Pr{let z ← f.trial c p e}[
    let v := p.choose z.2.1 z.2.2.1
    f.verifies z.2.1 v.1 v.2 ∧ ¬ ∃ w, z.2.2.2 = some w ∧ f.reads c v.1 w]

end Family
end Spec
