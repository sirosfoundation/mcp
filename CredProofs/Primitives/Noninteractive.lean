import CredProofs.Foundations.Law

/-! §II.B. Component algorithms, their experiments and client classes.
The verifier key is deliberately absent from the prover and simulator inputs. -/
namespace CredProofs.Primitives

/-- §II.B, a typed proof interface. U is the public commitment parameter,
    K the possibly private input to the verifier, X, W the local input and witness. -/
structure System (U K X W : Type) where
  Parameter : Type
  Proof : Type
  setup : Law Parameter
  prove : Parameter → U → X → W → Law (Option Proof)
  check : K → Parameter → U → X → Proof → Prop

namespace System
variable {U K X W : Type} (s : System U K X W)

/-- §II.B, aborts count as rejections. -/
def accepts (k : K) (h : s.Parameter) (u : U) (x : X) (p : Option s.Proof) : Prop :=
  succeeds (s.check k h u x) p

/-- §IV.D, observed local parameters and result, including refusal. -/
abbrev View := s.Parameter × Option s.Proof

/-- §IV.D, a standalone simulator must choose its setup before receiving the input. -/
structure Simulator where
  setup : Law s.Parameter
  run : s.Parameter → U → X → Law (Option s.Proof)

/-- §IV.D, eq:local, fixed public inputs and fixed local witness. -/
def real (u : U) (x : X) (w : W) : Law s.View := do
  let h ← s.setup
  return (h, ← s.prove h u x w)

/-- §IV.D, eq:local, no argument for the opening or credential. -/
def simulated (a : s.Simulator) (u : U) (x : X) : Law s.View := do
  let h ← a.setup
  return (h, ← a.run h u x)

/-- §II.B, failure on a fixed supported input. -/
noncomputable def failure (k : K) (u : U) (x : X) (w : W) : Cost :=
  probability (s.real u x w) fun z => ¬ s.accepts k z.1 u x z.2

/-- §II.C, pointwise completeness for an eligible domain. -/
def Complete (ok : K → U → X → W → Prop) (ε : Cost) : Prop :=
  ∀ k u x w, ok k u x w → s.failure k u x w ≤ ε

/-- §IV.D, simulation by one admissible algorithm across all eligible local openings. -/
def Private (ok : U → X → W → Prop) (permit : s.Simulator → Prop) (δ : Cost) : Prop :=
  ∃ a, permit a ∧ ∀ u x w, ok u x w →
    distance (s.real u x w) (s.simulated a u x) ≤ δ

end System

/-- §II.C and IV.B, a chosen-statement experiment with a challenger setup.
    A secret verification argument, if any, belongs in the scoring predicate. -/
structure Challenge where
  Public : Type
  Output : Type
  Witness : Type
  draw : Law Public
  accepts : Public → Output → Prop
  valid : Public → Output → Witness → Prop

namespace Challenge
variable (g : Challenge)

/-- §II.C, the prover is deterministic given the sampled tape and public draw. -/
abbrev Writer (T : Type) := g.Public → T → g.Output

/-- §II.C, additional reader coins are allowed, with no second prover tape. -/
abbrev Reader (T : Type) := g.Public → T → Law (Option g.Witness)

/-- §II.C, selection of permitted programs includes their tape distribution. -/
structure Rules where
  writer : (T : Type) → Law T → g.Writer T → Prop
  reader : (T : Type) → Law T → g.Writer T → g.Reader T → Prop

/-- §IV.B, one original draw shared by the submission and extraction. -/
def run {T : Type} (t : Law T) (p : g.Writer T) (e : g.Reader T) :
    Law (g.Public × g.Output × Option g.Witness) := do
  let h ← g.draw
  let r ← t
  return (h, p h r, ← e h r)

/-- §IV.B, eq:knowledge, accepted originals with missing or invalid evidence. -/
noncomputable def miss {T : Type} (t : Law T) (p : g.Writer T) (e : g.Reader T) : Cost :=
  probability (g.run t p e) fun z =>
    g.accepts z.1 z.2.1 ∧ ¬ succeeds (g.valid z.1 z.2.1) z.2.2

/-- §II.B, fix one extractor for the prover before sampling setup or the tape. -/
def Knowledge (a : g.Rules) (ε : Cost) : Prop :=
  ∀ (T : Type) (t : Law T) (p : g.Writer T), a.writer T t p →
    ∃ e, a.reader T t p e ∧ g.miss t p e ≤ ε

end Challenge
end CredProofs.Primitives
