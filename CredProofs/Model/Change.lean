import CredProofs.Model.Retained

/-! §VI. Honest counterparts have the same request. The old issuer,
    credential, hidden values and verification key can all differ. -/
namespace CredProofs.Model
open Primitives Installation
variable {c : Commitment} {L N : Nat} {f : Family c L N}
  {ms : f.Members}

/-- §VI.C, one core at a shared family and commitment scheme. -/
structure Side (f : Family c L N) (ms : f.Members) where
  Issuer : Type
  auth : Authentication c.Message Issuer L
  contextOK : Issuer → f.Request → Prop
  core : System c.Parameter auth.Key (CoreInput c Issuer f.Context L N)
    (CoreWitness c auth N)

namespace Side
variable (d : Side f ms)

/-- §VI.C, identical predicate algorithms by construction. -/
def installation : Installation f d.auth := ⟨d.contextOK,d.core,ms⟩

/-- §VI.C, one honest input before the setup draw. -/
structure Input (q : f.Request) where
  issuer : d.Issuer
  key : d.auth.Key
  witness : Witness f d.auth

variable {q : f.Request}

/-- §VI.C, eq:coverage, test the actual request under the indicated core. -/
def valid (v : d.Input q) := d.installation.eligible v.key (v.issuer,q) v.witness

/-- §VI.C, real distribution on the common retained view. -/
def kept (v : d.Input q) : Law (f.Retained ms) :=
  d.installation.retain <$> d.installation.real (v.issuer,q) v.witness

/-- §VI.C, simulated distribution on that same space. -/
def keptSim (sim : d.installation.Simulator) (v : d.Input q) : Law (f.Retained ms) :=
  d.installation.retain <$> d.installation.simulated sim (v.issuer,q)

/-- §VI.C, eq:coverage, one old counterpart per eligible new input.
    The choice need not be computable or shared with a simulator. -/
def covers (new : Side f ms) (matchInputs : ∀ q, d.Input q → new.Input q → Prop) : Prop :=
  ∀ q (y : new.Input q), new.valid y → ∃ x : d.Input q, d.valid x ∧ matchInputs q x y

/-- §VI.C, cor:selected. Matching only positions actually opened by the family. -/
def selected (new : Side f ms) (q : f.Request) (x : d.Input q) (y : new.Input q) : Prop :=
  x.witness.auxiliary = y.witness.auxiliary ∧
  ∀ i j, x.witness.messages (f.selected q i j) = y.witness.messages (f.selected q i j)

end Side

/-- §IV.E and §VI.A, one covered honest input. Drop an old proof by projection
    and attach a new one conditional on the original preparation. -/
structure Edit where
  Source : Type
  Kept : Type
  Extra : Type
  Preparation : Type
  real : Law Source
  simulated : Law Source
  oldAccept : Source → Prop
  drop : Source → Kept
  passes : Kept → Prop
  draw : Law Preparation
  retain : Preparation → Law Kept
  attach : Preparation → Law Extra
  check : Kept → Extra → Prop
  appendSim : Kept → Law Extra

namespace Edit
variable (d : Edit)

/-- §IV.E, infallible preparation, independent new proof at a fixed opening. -/
def extended : Law (d.Kept × d.Extra) := do
  let u ← d.draw
  return (← d.retain u, ← d.attach u)

/-- §IV.E, simulation uses only the available public retained observation. -/
def rebuild (y : d.Kept) : Law (d.Kept × d.Extra) := do
  return (y, ← d.appendSim y)

/-- §VI.A, removal of a predicate must recover the correct smaller honest law. -/
def covered : Prop :=
  sameLaw (d.draw >>= d.retain) (d.drop <$> d.real)

/-- §IV.E, all actual retained outcomes, including failed ones, remain visible. -/
def restriction : Prop :=
  d.covered ∧ ∀ x, possible d.real x → d.oldAccept x → d.passes (d.drop x)

/-- §IV.E, local failure on supported preparations and successful retained checks. -/
def addedFailure (δ : Cost) : Prop :=
  ∀ u, possible d.draw u → ∀ y, possible (d.retain u) y → d.passes y →
    probability (d.attach u) (fun z => ¬ d.check y z) ≤ δ

/-- §IV.E, local simulation compares the new parameter and proof jointly. -/
def addedPrivacy (δ : Cost) : Prop :=
  ∀ u, possible d.draw u → ∀ y, possible (d.retain u) y →
    distance (d.attach u) (d.appendSim y) ≤ δ

/-- §IV.E, new honest failure, with no rejection conditioning. -/
noncomputable def failure : Cost :=
  probability d.extended fun z => ¬ (d.passes z.1 ∧ d.check z.1 z.2)

end Edit
end CredProofs.Model
