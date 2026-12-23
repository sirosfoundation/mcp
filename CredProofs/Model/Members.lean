import CredProofs.Model.Selection

/-! App. B.B. Canonical splitting of a suite challenge. The challenged
    position is absent from the residual public tape, including its coins. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Model
open Primitives

/-- App. B.B, assemble a tuple only if every projected reader returned evidence. -/
def gather : (n : Nat) → {X : Fin n → Type} →
    ((i : Fin n) → Option (X i)) → Option ((i : Fin n) → X i)
  | 0, _, _ => some (fun i => Fin.elim0 i)
  | n+1, X, parts => do
    let x ← parts 0
    let xs ← gather n (X := fun i => X i.succ) fun i => parts i.succ
    return Fin.cases (motive := X) x xs

namespace Family
variable {c : Commitment} {N L : Nat} (f : Family c L N) (ms : f.Members)

/-- App. B.B, all parameters except that for occurrence i. -/
abbrev Rest (i : Fin f.count) := (j : Fin f.count) → j ≠ i → (ms j).Parameter

/-- App. B.B, no unused draw at i. -/
def others (i : Fin f.count) : Law (f.Rest ms i) :=
  independent f.count fun j =>
    if h : j = i then pure (fun ne => (ne h).elim)
    else (fun p _ => p) <$> (ms j).setup

/-- App. B.B, eq:project. Restore a tuple with the supplied local parameter
    at exactly one occurrence and the remaining parameters from the tape. -/
def insert (i : Fin f.count) (x : (ms i).Parameter) (r : f.Rest ms i) : f.Parameters ms :=
  fun j => if h : j = i then h.symm ▸ x else r j h

/-- App. B.B, the prover supplies the common parameter and the other public coordinates. -/
def occurrence (i : Fin f.count) : Selection.Projection (f.game ms) (f.memberGame ms i) where
  Other := c.Parameter × f.Rest ms i
  draw := do return (← c.setup,← f.others ms i)
  split x := (x.2 i,x.1,fun j _ => x.2 j)
  merge y := (y.2.1,f.insert ms i y.1 y.2.2)
  select _ z := (z.1,f.project z.2.1.1 z.2.1.2 i,z.2.2 i)

/-- App. B.B, the specific individual projections, without an authentication parameter. -/
def blocks : Selection.Blocks (f.game ms) f.count where
  part := f.memberGame ms
  project := f.occurrence ms
  assemble := gather f.count

end Family
end CredProofs.Model
