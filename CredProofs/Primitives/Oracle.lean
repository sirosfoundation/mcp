import CredProofs.Foundations.Service

/-! §§V.A–D. Finite lazy tables persist across refusals. The program can
    see the whole table only in experiments explicitly exposing it. -/
namespace CredProofs.Primitives

/-- §V.A, a finite cache with the reply returned for a repeated address. -/
abbrev Table (A W : Type) := A → Option W

/-- §V.B, uniform answers on a nonempty finite space. -/
structure Oracle (A W : Type) where
  equal : DecidableEq A
  fresh : Law W

namespace Oracle
variable {A W : Type} (o : Oracle A W)

/-- §V.B, word distribution condition for the pair-replay bound. -/
def Uniform [Fintype W] : Prop :=
  0 < Fintype.card W ∧ ∀ w, probability o.fresh (· = w) = (Fintype.card W : Cost)⁻¹

/-- §V.A, read a cell without drawing a new answer. -/
def lookup (t : Table A W) (a : A) : Option W := t a

/-- §V.A, a well-formed prior has finitely many cells, each with a unique reply. -/
def consistent (t : Table A W) : Prop := {a | (t a).isSome}.Finite

/-- §V.A, replies already returned by the oracle cannot be changed. -/
def extendsTable (t u : Table A W) : Prop :=
  consistent u ∧ ∀ a w, lookup t a = some w → lookup u a = some w

/-- §V.A, the table is a partial map. Enumeration order carries no public data. -/
def observe (t : Table A W) : A → Option W := lookup t

/-- §V.A, misses insert a fresh reply and hits cost one call with no draw. -/
def step (t : Table A W) (a : A) : Law (W × Table A W) := do
  match lookup t a with
  | some w => return (w,t)
  | none =>
    let w ← o.fresh
    letI := o.equal
    return (w,Function.update t a (some w))

/-- §V.A, execute all attempted calls, even if X itself records a refusal. -/
def run {X : Type} {n : Nat} (t : Table A W) (p : Law (Client A W X n)) :
    Law (X × Table A W) := interact o.step n t p

end Oracle
end CredProofs.Primitives
