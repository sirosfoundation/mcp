import CredProofs.Model.Independent

/-! §IV.B, eq:project. The challenger samples one part of the public
parameters. The projected prover supplies the rest on its own tape. -/
namespace CredProofs.Model
open Primitives
variable {c : Commitment} {I : Type} {L N : Nat}

namespace Family
variable (f : Family c L N) (ms : f.Members)

/-- §IV.B, the family game makes no call to an authentication relation. -/
def game : Challenge where
  Public := c.Parameter × f.Parameters ms
  Output := c.Parameter × f.Input × f.Answers ms
  Witness := f.Witness
  draw := do return (← c.setup, ← f.setup ms)
  accepts h z := z.1 = h.1 ∧ f.WellFormed z.2.1.1 ∧
    f.verify ms h.2 h.1 z.2.1 z.2.2
  valid h z w := f.relation h.1 z.2.1 w

/-- §A.B, interpreted per §IV.B. The challenger supplies the honest
    commitment parameter and just this member's proof setup. -/
def memberGame (i : Fin f.count) : Challenge where
  Public := c.Parameter × (ms i).Parameter
  Output := c.Parameter × f.LocalInput i × Option (ms i).Proof
  Witness := f.LocalWitness i
  draw := do return (← c.setup, ← (ms i).setup)
  accepts h z := z.1 = h.1 ∧
    (f.member i).supported z.2.1.indices z.2.1.argument z.2.1.context ∧
    (ms i).accepts () h.2 h.1 z.2.1 z.2.2
  valid h z w := f.localRelation h.1 i z.2.1 w

end Family

namespace Installation
variable {f : Family c L N} {a : Authentication c.Message I L}
    (s : Installation f a)

/-- §IV.B, the original public submission is chosen after setup. -/
abbrev Submission := Statement f I × s.Packet

/-- §IV.B, common deterministic submitted request and presentation. -/
abbrev Writer (T : Type) := s.Parameters → T → s.Submission

/-- §IV.B, family proof parameters on the core prover's tape are public samples. -/
abbrev CoreTape (T : Type) := c.Parameter × f.Parameters s.members × T

/-- §IV.B, core proof parameters on the family prover's tape are public samples. -/
abbrev FamilyTape (T : Type) := s.core.Parameter × T

variable {T : Type}

/-- §IV.B, eq:project, distribution of (u, family parameters, t). -/
def coreTape (t : Law T) : Law (s.CoreTape T) := do
  let u ← c.setup
  let h ← f.setup s.members
  return (u,h,← t)

/-- §IV.B, eq:project, distribution of (core parameters, t). -/
def familyTape (t : Law T) : Law (s.FamilyTape T) := do
  let h ← s.core.setup
  return (h, ← t)

/-- §IV.B, the family checks that the projected parameter matches its challenge. -/
def projectFamily (p : s.Writer T) : (f.game s.members).Writer (s.FamilyTape T) :=
  fun h v =>
    let z := p (h.1,v.1,h.2) v.2
    (h.1,(z.1.2,z.2.1),z.2.2.2)

/-- §IV.B, local extractor types, each on its original prover's tape. -/
structure Readers (T : Type) where
  core : s.core.Parameter → s.CoreTape T → Law (Option (CoreWitness c a N))
  family : (f.game s.members).Reader (s.FamilyTape T)

/-- §IV.B, run both local readers on the same setup and tape. -/
def readBoth (e : s.Readers T) (h : s.Parameters) (v : T) :
    Law (Option (CoreWitness c a N) × Option f.Witness) := do
  let x ← e.core h.2.1 (h.1,h.2.2,v)
  return (x, ← e.family (h.1,h.2.2) (h.2.1,v))

/-- §III.C, assemble the actual returned values and auxiliary witnesses. -/
def combine (x : Option (CoreWitness c a N) × Option f.Witness) :
    Option (Evidence f a) := do
  let l ← x.1
  let r ← x.2
  return (⟨l.messages,l.credential,fun i => (r i).auxiliary⟩,l.coins)

/-- §III.C, one ordered list of actual opening pairs across all role occurrences. -/
def comparisons (q : f.Request) (l : CoreWitness c a N) (r : f.Witness) :
    List (c.Opening × c.Opening) :=
  (List.ofFn fun i => List.ofFn fun j =>
    let t := q.slots i j
    ((l.messages (q.positions t),l.coins t), ((r i).values j, (r i).coins j))).flatten

/-- §III.C, a single candidate for the binding game. -/
noncomputable def firstConflict (q : f.Request)
    (x : Option (CoreWitness c a N) × Option f.Witness) : Option (c.Opening × c.Opening) :=
  open Classical in
  do
    let l ← x.1
    let r ← x.2
    (comparisons q l r).find? fun pair => decide (pair.1.1 ≠ pair.2.1)

/-- §IV.B, the actual binding client receives only the commitment parameter. -/
noncomputable def bindingClient (t : Law T) (p : s.Writer T) (e : s.Readers T) :
    c.Client := fun u => do
  let h ← s.core.setup
  let g ← f.setup s.members
  let v ← t
  let z := p (u,h,g) v
  return firstConflict z.1.2 (← s.readBoth e (u,h,g) v)

end Installation
end CredProofs.Model
