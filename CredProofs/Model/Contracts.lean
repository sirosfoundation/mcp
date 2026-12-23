import CredProofs.Model.Early
import CredProofs.Model.Change
import CredProofs.Model.Stages

/-! §IV. Explicit parameter laws and experiment domains. -/
namespace CredProofs.Model
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (s : Installation f a)

/-- §IV.A, the core contract before either local parameter is drawn. -/
def Installation.coreComplete (δ : Cost) : Prop :=
  ∀ k u x v, possible c.setup u → a.registered x.issuer k →
    coreRelation a k u x v → s.core.failure k u x v ≤ δ

/-- §IV.A, the family contract is conditional on the common public parameter.
    Family setup and coins are sampled inside the experiment. -/
def Installation.familyComplete (δ : Cost) : Prop :=
  ∀ u x v, possible c.setup u → f.WellFormed x.1 → f.relation u x v →
    probability (f.view s.members u x v)
      (fun z => ¬ f.verify s.members z.1 u x z.2) ≤ δ

/-- §IV.D, total preparation followed by two independent local draws, with
    separate optional outputs. Neither refusal filters the other result. -/
def Installation.preparedView (x : Statement f I) (w : Witness f a) : Law s.View := do
  let u ← c.setup
  let ρ ← c.tape N
  let C := commitments u x.2 w.messages ρ
  let h ← s.core.real u (coreInput x C) (coreWitness w ρ)
  let r ← f.view s.members u (x.2,C) (familyWitness x.2 w ρ)
  return ((u,h.1,r.1),C,h.2,r.2)

/-- §IV.D, the execution hypothesis includes the law of the whole visible view. -/
def Installation.independentVisible : Prop :=
  ∀ k x w, s.eligible k x w → sameLaw (s.real x w) (s.preparedView x w)

/-- §IV.C, the public descriptor determines the scoring key. At each supported
    issuer it is registered. Records represent exactly vectors and matching
    ignores which valid authentication of the logged vector is returned. -/
def Early.publicVectors {s : Installation f a} (g : Early s) : Prop :=
  (∀ i st, possible g.start (i,st) → a.registered i (g.key i)) ∧
  ∃ encode : (Fin L → c.Message) ≃ a.Record,
    ∀ i m v sig, a.matchRecord i (encode m) v sig ↔ v = m

/-- §IV.E, one existing-slot extension at a fixed request. The public input
    is recovered from the retained view, including on simulated support.
    A changed context or commitment list requires a new restriction proof. -/
structure Added (d : Edit) where
  U : Type
  X : Type
  W : Type
  setup : Law U
  project : d.Kept → U × X
  input : d.Preparation → U × X × W
  valid : U → X → W → Prop
  honest : U → X → W → Law d.Extra
  simulated : U → X → Law d.Extra
  verify : U → X → d.Extra → Prop

namespace Added
variable {d : Edit} (z : Added d)

/-- §IV.E, wiring is checked on supported preparations and retained
    outputs. The appended simulator is one total map on both experiments. -/
def wired : Prop :=
  (∀ y, d.appendSim y = z.simulated (z.project y).1 (z.project y).2) ∧
  ∀ p, possible d.draw p →
    let t := z.input p
    possible z.setup t.1 ∧ z.valid t.1 t.2.1 t.2.2 ∧
    sameLaw (d.attach p) (z.honest t.1 t.2.1 t.2.2) ∧
    ∀ y, possible (d.retain p) y →
      z.project y = (t.1,t.2.1) ∧ d.check y = z.verify t.1 t.2.1

/-- §IV.E, all supported public parameters and valid local inputs. -/
def complete (δ : Cost) : Prop :=
  ∀ u x w, possible z.setup u → z.valid u x w →
    probability (z.honest u x w) (fun y => ¬ z.verify u x y) ≤ δ

/-- §IV.E, parameter and response simulation at the same local domain. -/
def accurate (δ : Cost) : Prop :=
  ∀ u x w, possible z.setup u → z.valid u x w →
    distance (z.honest u x w) (z.simulated u x) ≤ δ

end Added
end CredProofs.Model
