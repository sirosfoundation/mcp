import CredProofs.Security.Concrete.Slots

/-! §VII.C. Append all collection calls to a client. Undo exactly the suffix already appended when recovering the bare packet. Optional skipped calls need no padding reads. -/
namespace CredProofs.Security.Concrete.Collected
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat} {o : Oracle A Word}

open Concrete.Slots

def trim (a : List (A × Word)) (n : Nat) := a.take (a.length - n)

def complete (d : Slots.Client A I S T N P q) (key : P → Fin m → A) :
    Slots.Client A I S T N P (q+m) where
  coins := d.coins
  query k s n t := Fin.addCases (d.query k s n t) fun j a =>
    some (key (d.send k s n t (trim a j.val)) j)
  send k s n t a := d.send k s n t (trim a m)

theorem trimmed (a b : List (A × Word)) : trim (a ++ b) b.length = a := by
  simp [trim]

variable (d : Slots.Client A I S T N P q) (key : P → Fin m → A)
  (k : I) (s : S) (n : N) (t : T)

theorem early (i : Fin q) (a : List (A × Word)) :
    (complete d key).query k s n t (Fin.castAdd m i) a = d.query k s n t i a := by
  simp [complete]

theorem later (i : Fin m) (a b : List (A × Word)) (h : b.length = i.val) :
    (complete d key).query k s n t (Fin.natAdd q i) (a ++ b) =
      some (key (d.send k s n t a) i) := by
  simp only [complete,Fin.addCases_right,← h,trimmed]

theorem bare (a b : List (A × Word)) (h : b.length = m) :
    (complete d key).send k s n t (a ++ b) = d.send k s n t a := by
  change d.send k s n t (trim (a ++ b) m) = _
  rw [← h,trimmed]

end

end CredProofs.Security.Concrete.Collected
