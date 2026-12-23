import Spec.Predicate.Native

namespace Proofs.Native
open Spec.Native
variable {n : Nat} {p : Ports n} {Q B : Type}

/-- A certificate is a construction in the proof layer. -/
structure Certificate (p : Ports n) (Q B : Type) where
  data : Joint p Q B
  sound : data.Qualified p

def certify (j : Joint p Q B) (s : Split p Q B) (localProof : p.Qualified)
    (matchesInput : s.Matches p j) : Certificate p Q B where
  data := j
  sound q b h i := by
    rw [matchesInput.2 q b i]
    exact localProof _ _ _ _ (matchesInput.1 q b h i)

theorem decorated (a : Decoration p) (law : p.Qualified)
    (ok : a.Respects p) : a.Qualified p :=
  fun i u x y h => law _ _ _ _ (ok i u x y h)

end Proofs.Native
