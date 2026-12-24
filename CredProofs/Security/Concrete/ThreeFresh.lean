import CredProofs.Security.Concrete.ThreeReads

/-! §VII. At three fresh addresses sample independent replies, retaining only the writes that were made. -/
namespace CredProofs.Security.Concrete.ThreeFresh
open OracleComp ENNReal Schemes Primitives

noncomputable section
open Concrete.Footprint Concrete.Writes
variable {A W : Type} (o : Oracle A W) (t : Table A W) (a : Fin 3 → A)

open Concrete.ThreeReads
variable (before : Prop) (afterTwo : W → W → Prop)

def words : Law (Fin 3 → W) := do
  let x ← o.fresh
  let y ← o.fresh
  let z ← o.fresh
  return ![x,y,z]

def pair (w : Fin 3 → W) :=
  put o (put o t (a 0) (w 0)) (a 1) (w 1)
def triple (w : Fin 3 → W) :=
  put o (pair o t a w) (a 2) (w 2)

open scoped Classical in
def record (w : Fin 3 → W) : Trial A W :=
  if before then
    if afterTwo (w 0) (w 1) then (some w,triple o t a w) else (none,pair o t a w)
  else (none,t)

theorem fresh (inj : Function.Injective a) (clear : ∀ i, t (a i) = none) :
    run o t a before afterTwo =ᵈ (do let w ← words o; pure (record o t a before afterTwo w)) := by
  classical
  by_cases pre : before
  · have y (x : W) := (other o t (a 0) (a 1) x (inj.ne (by decide))).trans (clear 1)
    have z (x y : W) : put o (put o t (a 0) x) (a 1) y (a 2) = none := by
      rw [other _ _ _ _ _ (inj.ne (by decide)),other _ _ _ _ _ (inj.ne (by decide)),clear]
    simp only [run,ite_eq_left pre,Writes.fresh o t _ (clear 0),bind_assoc,pure_bind,words]
    apply EvalDistEq.bind_right
    intro x
    simp only [Writes.fresh o _ _ (y x),bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro b
    by_cases ok : afterTwo x b
    · simp only [ite_eq_left ok,Writes.fresh o _ _ (z x b),bind_assoc,pure_bind]
      apply EvalDistEq.bind_right
      intro c
      unfold record
      change _ =ᵈ pure (if before then if afterTwo x b then _ else _ else _)
      rw [ite_eq_left pre,ite_eq_left ok]
      exact EvalDistEq.rfl
    · rw [ite_eq_right ok]
      refine (EvalDistEq.bind_const o.fresh _).symm.trans ?_
      apply EvalDistEq.bind_right
      intro c
      unfold record
      change _ =ᵈ pure (if before then if afterTwo x b then _ else _ else _)
      rw [ite_eq_left pre,ite_eq_right ok]
      exact EvalDistEq.rfl
  · simp only [run,record,ite_eq_right pre]
    exact (EvalDistEq.bind_const _ _).symm
end

end CredProofs.Security.Concrete.ThreeFresh
