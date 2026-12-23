import CredProofs.Model.Presentation
import CredProofs.Foundations.Independent

/-! §§II.C, III.C and IV. The independent program shows even the outcomes of
    components which fail. Its simulator samples setup before learning x. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat}

namespace Family
variable (f : Family c L N) (ms : f.Members)

/-- §III.B, ordered public parameters of the suite. -/
abbrev Parameters := (i : Fin f.count) → (ms i).Parameter

/-- §IV.D, retained local results, including each separate failure. -/
abbrev Answers := (i : Fin f.count) → Option (ms i).Proof

/-- §II.C, independent sampling over the actual list of occurrences. -/
def setup : Law (f.Parameters ms) :=
  independent f.count (fun i => (ms i).setup)

/-- §III.B, each predicate prover receives only its selected private inputs. -/
def present (h : f.Parameters ms) (u : c.Parameter) (x : f.Input)
    (w : f.Witness) : Law (f.Answers ms) :=
  independent f.count fun i => (ms i).prove (h i) u (f.project x.1 x.2 i) (w i)

/-- §III.B, exactly the conjunction of the native tests on derived inputs. -/
def verify (h : f.Parameters ms) (u : c.Parameter) (x : f.Input)
    (ys : f.Answers ms) : Prop :=
  ∀ i, (ms i).accepts () (h i) u (f.project x.1 x.2 i) (ys i)

/-- §IV.D, local real suite output with setup. -/
def view (u : c.Parameter) (x : f.Input) (w : f.Witness) :
    Law (f.Parameters ms × f.Answers ms) := do
  let h ← f.setup ms
  return (h, ← f.present ms h u x w)

/-- §IV.D, a joint suite simulator may correlate its members' outputs. -/
structure Simulator where
  setup : Law (f.Parameters ms)
  run : f.Parameters ms → c.Parameter → f.Input → Law (f.Answers ms)

/-- §IV.D, local simulated suite output with setup. -/
def simulation (a : f.Simulator ms) (u : c.Parameter) (x : f.Input) :
    Law (f.Parameters ms × f.Answers ms) := do
  let h ← a.setup
  return (h, ← a.run h u x)

/-- App. B.B, build the suite simulator from the selected local algorithms. -/
def byMember (a : (i : Fin f.count) → (ms i).Simulator) : f.Simulator ms where
  setup := independent f.count (fun i => (a i).setup)
  run h u x := independent f.count fun i => (a i).run (h i) u (f.project x.1 x.2 i)

end Family

namespace Installation
variable {f : Family c L N} {a : Authentication c.Message I L} (s : Installation f a)

/-- §II.C, all public parameters, including the shared commitment parameter. -/
abbrev Parameters := c.Parameter × s.core.Parameter × f.Parameters s.members

/-- §III.C, the public commitments and the two component outputs. -/
abbrev Packet := (Fin N → c.Word) × Option s.core.Proof × f.Answers s.members

/-- §IV.D, the complete observation. -/
abbrev View := s.Parameters × s.Packet

/-- §II.C, setup precedes preparation and is independent of the request. -/
def setup : Law s.Parameters := do
  let u ← c.setup
  let h ← s.core.setup
  return (u, h, ← f.setup s.members)

/-- §IV.D, present at a specified tape. No dependence of later inputs on core success. -/
def atTape (pp : s.Parameters) (x : Statement f I) (w : Witness f a)
    (ρ : Fin N → c.Coin) : Law s.Packet := do
  let C := commitments pp.1 x.2 w.messages ρ
  let h ← s.core.prove pp.2.1 pp.1 (coreInput x C) (coreWitness w ρ)
  let y ← f.present s.members pp.2.2 pp.1 (x.2, C) (familyWitness x.2 w ρ)
  return (C,h,y)

/-- §II.A, one honest commitment draw per slot. -/
def present (pp : s.Parameters) (x : Statement f I) (w : Witness f a) : Law s.Packet :=
  c.tape N >>= s.atTape pp x w

/-- §IV.D, honest joint law at a fixed input. -/
def real (x : Statement f I) (w : Witness f a) : Law s.View := do
  let pp ← s.setup
  return (pp, ← s.present pp x w)

/-- §III.C, joint verification on the submitted commitments. -/
def verify (k : a.Key) (pp : s.Parameters) (x : Statement f I) (π : s.Packet) : Prop :=
  s.aligned k x ∧
  s.core.accepts k pp.2.1 pp.1 (coreInput x π.1) π.2.1 ∧
  f.verify s.members pp.2.2 pp.1 (x.2, π.1) π.2.2

/-- §II.B, probability of rejection on the infallible-preparation path. -/
noncomputable def failure (k : a.Key) (x : Statement f I) (w : Witness f a) : Cost :=
  probability (s.real x w) fun z => ¬ s.verify k z.1 x z.2

/-- §IV.D, public setup is fixed by the simulator independently of its later input. -/
structure Simulator where
  setup : Law s.Parameters
  run : s.Parameters → Statement f I → Law s.Packet

/-- §IV.D, equality of the visible commitment-parameter marginal, before
    the simulator receives a public request. -/
def honestSetup (b : s.Simulator) : Prop := sameLaw (Prod.fst <$> b.setup) c.setup

/-- §IV.D, compare the complete public outcome including setup and refusals. -/
def simulated (b : s.Simulator) (x : Statement f I) : Law s.View := do
  let pp ← b.setup
  return (pp, ← b.run pp x)

/-- §IV.D, the specific simulator committing to a fixed public dummy. -/
def dummy (d : c.Message) (head : s.core.Simulator)
    (rest : f.Simulator s.members) : s.Simulator where
  setup := do
    let u ← c.setup
    let h ← head.setup
    return (u, h, ← rest.setup)
  run pp x := do
    let ρ ← c.tape N
    let C := fun j => c.commit pp.1 d (ρ j)
    let h ← head.run pp.2.1 pp.1 (coreInput x C)
    return (C, h, ← rest.run pp.2.2 pp.1 (x.2,C))

/-- §II.B, use the same simulator across all eligible input pairs. -/
def Accurate (b : s.Simulator) (δ : Cost) : Prop :=
  ∀ (k : a.Key) (x : Statement f I) (w : Witness f a), s.eligible k x w →
    distance (s.real x w) (s.simulated b x) ≤ δ

/-- §VI.B, eq:view, forget only the credential proof and its own parameters. -/
def retain (z : s.View) :
    c.Parameter × (Fin N → c.Word) × f.Parameters s.members × f.Answers s.members :=
  (z.1.1,z.2.1,z.1.2.2,z.2.2.2)

end Installation
end CredProofs.Model
