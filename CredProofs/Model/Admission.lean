import CredProofs.Model.Projection

/-! §§II.C and IV.B–C. A public key can vary with the issuer selected in
    the experiment. A keyed installation may fix the verifier input.
    Neither choice supplies private keys to a projected prover. -/
namespace CredProofs.Model.Installation
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (s : Installation f a) (key : I → a.Key)

/-- §IV.B, eq:project. The scoring key follows the submitted issuer. -/
def coreTrial : Challenge where
  Public := s.core.Parameter
  Output := c.Parameter × CoreInput c I f.Context L N × Option s.core.Proof
  Witness := CoreWitness c a N
  draw := s.core.setup
  accepts h z := a.registered z.2.1.issuer (key z.2.1.issuer) ∧
    s.core.accepts (key z.2.1.issuer) h z.1 z.2.1 z.2.2
  valid _ z v := coreRelation a (key z.2.1.issuer) z.1 z.2.1 v

/-- §IV.B, eq:knowledge. Score the original, including its chosen issuer. -/
def trial : Challenge where
  Public := s.Parameters
  Output := s.Submission
  Witness := Witness f a
  draw := s.setup
  accepts h z := s.verify (key z.1.1) h z.1 z.2
  valid _ z w := relation (key z.1.1) z.1 w

/-- §IV.B, the stronger outcome retains the recovered openings. -/
def openedTrial : Challenge where
  Public := s.Parameters
  Output := s.Submission
  Witness := Evidence f a
  draw := s.setup
  accepts h z := s.verify (key z.1.1) h z.1 z.2
  valid h z r := opens (key z.1.1) h.1 z.1 z.2.1 r

/-- §§II.C, IV.B, eq:project. Local admissibility is supplied separately. -/
structure Classes where
  core : (s.coreTrial key).Rules
  family : (f.game s.members).Rules
  binding : c.Client → Prop

/-- §II.C, increasing the budget retains all admitted writers and readers.
    The local guarantees still have to be checked at the larger class. -/
def includes {g : Challenge} (small large : g.Rules) : Prop :=
  (∀ T t p, small.writer T t p → large.writer T t p) ∧
  ∀ T t p e, small.reader T t p e → large.reader T t p e

/-- §II.C, a schedule of admissible programs, fixed before a budget is chosen. -/
structure Scale (X : Type _) (extendsTo : X → X → Prop) where
  get : Nat → X
  grows : ∀ i j, i ≤ j → extendsTo (get i) (get j)

/-- §IV.B, all local games and the comparison program at the same budget. -/
abbrev LocalScale := Scale (s.Classes key) fun x y =>
  includes x.core y.core ∧ includes x.family y.family ∧ ∀ p, x.binding p → y.binding p

/-- §IV.B, simultaneous eligibility of the writer and its joint reader. -/
abbrev Programs (g : Challenge) := Scale g.Rules includes

/-- §IV.C, monotone admission of signing clients and of returned readers. -/
abbrev Access (X : Type) := Scale (X → Prop) fun x y => ∀ p, x p → y p

variable {T : Type}

/-- §IV.B, eq:project. Same projection at a public or a fixed private scoring key. -/
def submitCore (p : s.Writer T) : (s.coreTrial key).Writer (s.CoreTape T) :=
  fun h v =>
    let z := p (v.1,h,v.2.1) v.2.2
    (v.1,coreInput z.1 z.2.1,z.2.2.1)

/-- §IV.B, both actual projected writers lie in the stated local classes. -/
def projects (b : s.Classes key) (t : Law T) (p : s.Writer T) : Prop :=
  b.core.writer _ (s.coreTape t) (s.submitCore key p) ∧
  b.family.writer _ (s.familyTape t) (s.projectFamily p)

/-- §IV.B, admissible reader pairs for exactly these writers and tape laws. -/
def allowed (b : s.Classes key) (t : Law T) (p : s.Writer T) (e : s.Readers T) : Prop :=
  b.core.reader _ (s.coreTape t) (s.submitCore key p) e.core ∧
  b.family.reader _ (s.familyTape t) (s.projectFamily p) e.family

/-- §IV.B, use the same setup, original tape and submission in both branches. -/
def joint (e : s.Readers T) : (s.openedTrial key).Reader T :=
  fun h v => combine <$> s.readBoth e h v

/-- §IV.B, the ordinary reader forgets only the opening coins. -/
def ordinary (e : s.Readers T) : (s.trial key).Reader T :=
  fun h v => (fun r => (combine r).map Prod.fst) <$> s.readBoth e h v

/-- §IV.B, closure for a particular input program and permitted joint reader. -/
def closes (b : s.Classes key) (t : Law T) (p : s.Writer T)
    (permitted : s.Readers T → Prop) : Prop :=
  s.projects key b t p ∧ ∀ e, s.allowed key b t p e →
    permitted e ∧ b.binding (s.bindingClient t p e)

/-- §IV.B, component and binding obligations for a single choice of classes. -/
def qualified (b : s.Classes key) (head rest bind : Cost) : Prop :=
  (s.coreTrial key).Knowledge b.core head ∧
  (f.game s.members).Knowledge b.family rest ∧ c.Binding b.binding bind

end CredProofs.Model.Installation
