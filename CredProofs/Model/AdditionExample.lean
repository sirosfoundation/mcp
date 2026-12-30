import CredProofs.Model.AdditionRecovery
import CredProofs.Model.Examples

/-! §VI.D. Two Boolean coordinates of one signed attribute share one commitment.
This finite example concerns knowledge. No hiding or issuer security is claimed. -/
namespace CredProofs.Model.Examples.More
open Installation Primitives

/-- §VI.D, public setup masks one coordinate by a reversible Boolean permutation. -/
def c : Commitment where
  Message := Bool × Bool
  Parameter := Bool
  Word := Bool × Bool
  Coin := Unit
  setup := fair
  fresh := pure ()
  commit u m _ := (u ^^ m.1,m.2)

/-- §VI.D, the retained rule requires the first coordinate. -/
def f := singleton c fun m => m.1 = true

/-- §VI.D, the original authentication relation forces the first coordinate. -/
def auth := authentication c fun _ m => m.1 = true

/-- §VI.D, the core reads the actual submitted value and checks authentication. -/
def decodePair (u : Bool) (x : CoreInput c Bool Unit 1 1) : CoreWitness c auth 1 :=
  ⟨fun _ => (u ^^ (x.commitments 0).1,(x.commitments 0).2),(),fun _ => ()⟩

/-- §VI.D, the defective retained checker accepts every present proof. -/
def old : Installation f auth where
  contextOK _ _ := True
  members := tests c (fun m => m.1 = true) (fun _ _ => true)
  core := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun k _ u z _ => coreRelation auth k u z (decodePair u z) }

/-- §VI.D, the new native predicate genuinely checks the second coordinate. -/
def d : Addition f where
  rule := {
    arity := 1
    Input := Unit
    Auxiliary := Unit
    supported := fun _ _ _ => True
    holds := fun _ _ m _ => (m 0).2 = true }
  system := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ _ x _ => (x.chosen (0 : Fin 1)).2 = true }

/-- §VI.D, the very installation studied by both generic routes. -/
abbrev enlarged := d.install old

/-- §VI.D, both occurrences use the same signed position at a single request. -/
def request : d.family.Request := ⟨[],id,(),fun _ _ => 0,
  Fin.cases (motive := fun i => (d.family.member i).Input) () (fun _ => ())⟩

/-- §VI.D, complete earlier evidence including the opening. -/
def evidence (m : Bool × Bool) : Evidence f auth :=
  (⟨fun _ => m,(),fun _ => ()⟩,fun _ => ())

/-- §VI.D, fixed writer with present component proofs for every setup. -/
def submit (m : Bool × Bool) : enlarged.Writer Unit :=
  fun h _ => ((true,request),(fun _ => c.commit h.1 m ()),some (),
    Fin.cases (motive := fun i => Option (enlarged.members i).Proof) (some ()) (fun _ => some true))

/-- §VI.D, the projection that presentation closure must admit. -/
def projected := enlarged.projectFamily (submit (false,true))

/-- §VI.D, actual tape of the projected writer. -/
def tape := enlarged.familyTape (pure ())

/-- §VI.D, the projected, retained proof in the earlier suite experiment. -/
def retained := (d.previous old.members).writer projected

/-- §VI.D, tape supplied to that retained writer by the canonical block projection. -/
def saved := (d.previous old.members).tape tape

end CredProofs.Model.Examples.More
