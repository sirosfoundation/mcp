import CredProofs.Security.Concrete.HeldView

/-! App. E.B. On a hit use the stored answer and leave it alone. The auxiliary independent words are used for misses only. DATE alone takes two steps. -/
namespace CredProofs.Security.Concrete.Lookup
open OracleComp ENNReal Schemes Primitives

open Concrete.Writes Concrete.Triad Concrete.Kept Schemes.Honest
noncomputable section
variable {A : Type} (eq : DecidableEq A) (pm : Bool) (t : Table A Word)
local notation "o" => (Oracle.mk eq word)
variable (a : Fin 3 → A)

def coin (q : A) (w : Word) : Word := (t q).getD w

theorem single (q : A) : (o).step t q =ᵈ (do
    let x ← word
    pure (coin t q x,put o t q (coin t q x))) := by
  cases h : t q with
  | none => rw [fresh _ _ _ h]; simp only [coin,h,Option.getD_none]; exact EvalDistEq.rfl
  | some v =>
    have hu : put o t q v = t := by
      funext i
      by_cases e : i = q
      · rw [e,same,h]
      · exact other _ _ _ _ _ e
    simp only [Oracle.step,Oracle.lookup,h,coin,Option.getD_some,hu]
    exact (EvalDistEq.bind_const _ _).symm

def read : Law (Words × Table A Word) := do
  let (x,u) ← (o).step t (a 0)
  let (y,v) ← (o).step u (a 1)
  if pm then
    let (z,q) ← (o).step v (a 2)
    pure (![x,y,z],q)
  else pure (![x,y,0],v)

def lookup (w : Words) : Words :=
  ![coin t (a 0) (w 0),coin t (a 1) (w 1),if pm then coin t (a 2) (w 2) else 0]

def store (w : Words) :=
  (cells pm a w).foldl (fun u c => put o u c.1 c.2) t

theorem supplied (inj : Function.Injective a) :
    read eq pm t a =ᵈ (do
      let w ← words
      let z := lookup pm t a w
      pure (z,store eq pm t a z)) := by
  have b := inj.ne (show (1:Fin 3) ≠ 0 by decide)
  have c := inj.ne (show (2:Fin 3) ≠ 0 by decide)
  have d := inj.ne (show (2:Fin 3) ≠ 1 by decide)
  unfold read Kept.words
  refine ((single eq t (a 0)).bind_left _).trans ?_
  simp only [bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro x
  refine ((single eq _ (a 1)).bind_left _).trans ?_
  simp only [bind_assoc,pure_bind,coin,other _ _ _ _ _ b]
  apply EvalDistEq.bind_right
  intro y
  cases pm with
  | false =>
    simp only [Bool.false_eq_true,ite_false,lookup,store,cells,coin,Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact (EvalDistEq.bind_const word _).symm
  | true =>
    simp only [ite_true]
    refine ((single eq _ (a 2)).bind_left _).trans ?_
    simp only [bind_assoc,pure_bind,coin,other _ _ _ _ _ c,other _ _ _ _ _ d]
    apply EvalDistEq.bind_right
    intro z
    exact EvalDistEq.rfl

end

end CredProofs.Security.Concrete.Lookup
