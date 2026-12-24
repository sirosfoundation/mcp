import CredProofs.Security.Concrete.Writes
import CredProofs.Schemes.OnePass

/-! §VII.C. The one-pass observation retains a prefix on a late refusal. Every returned packet has all four replies in the returned table. -/
namespace CredProofs.Security.Concrete.Restore
open OracleComp ENNReal Schemes Primitives

open Concrete.Writes Schemes.OnePass
noncomputable section
variable {A W P : Type} (o : Oracle A W) (t : Table A W) (a : Fin 4 → A) (w : Fin 4 → W)

def resume (out : Option P) : Option P × Table A W :=
  let := o.equal
  restore t ⟨some (fun i => (a i.castSucc,w i.castSucc)),
    out.map (fun p => ((a 3,w 3),p))⟩

def blocked : Bool := (List.finRange 3).any (fun i => (t (a i.castSucc)).isSome)

theorem reduces (out : Option P) :
    resume o t a w out = if blocked t a then (none,t)
      else
        let u := prep o t a (w 0) (w 1) (w 2)
        match out with
        | none => (none,u)
        | some p => if (u (a 3)).isSome then (none,u) else (some p,Writes.all o t a w) := by
  cases out <;> rfl

theorem late (clear : ∀ i, t (a i) = none) :
    resume o t a w (none : Option P) = (none,prep o t a (w 0) (w 1) (w 2)) := by
  simp [reduces,blocked,clear]

theorem on_release (p : P) (ha : Function.Injective a) (clear : ∀ i, t (a i) = none) :
    resume o t a w (some p) = (some p,Writes.all o t a w) := by
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := facts a ha
  have empty : prep o t a (w 0) (w 1) (w 2) (a 3) = none := by
    rw [prep,other _ _ _ _ _ h₃,other _ _ _ _ _ h₂,other _ _ _ _ _ h₁,clear]
  simp [reduces,blocked,clear,empty]

theorem released (out : Option P) (p : P) (u : Table A W)
    (h : resume o t a w out = (some p,u)) :
    out = some p ∧ u = Writes.all o t a w := by
  rw [reduces] at h
  split at h
  · cases h
  cases out with
  | none => cases h
  | some x =>
    dsimp only at h
    split at h
    · cases h
    · exact ⟨(Prod.mk.inj h).1,(Prod.mk.inj h).2.symm⟩
end

end CredProofs.Security.Concrete.Restore
