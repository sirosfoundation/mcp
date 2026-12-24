import CredProofs.Security.Concrete.SharpDisplay

/-! §VII.C. Four distinct misses are four independent draws. A late refusal makes exactly the first three writes. -/
namespace CredProofs.Security.Concrete.Writes
open OracleComp ENNReal Schemes Primitives

noncomputable section
variable {A W : Type} (o : Oracle A W)

def put (t : Table A W) (a : A) (w : W) : Table A W :=
  let := o.equal
  Function.update t a (some w)

theorem other (t : Table A W) (a b : A) (w : W) (h : b ≠ a) :
    put o t a w b = t b := by
  let := o.equal
  exact Function.update_of_ne h _ _

theorem same (t : Table A W) (a : A) (w : W) : put o t a w a = some w := by
  let := o.equal
  exact Function.update_self ..

theorem fresh (t : Table A W) (a : A) (h : t a = none) :
    o.step t a = (do let w ← o.fresh; pure (w,put o t a w)) := by
  simp only [Oracle.step,Oracle.lookup,h,put]

variable (t : Table A W) (a : Fin 4 → A)

def prep (x y z : W) :=
  put o (put o (put o t (a 0) x) (a 1) y) (a 2) z

def all (w : Fin 4 → W) :=
  put o (prep o t a (w 0) (w 1) (w 2)) (a 3) (w 3)

def words : Law (Fin 4 → W) := do
  let x ← o.fresh
  let y ← o.fresh
  let z ← o.fresh
  let w ← o.fresh
  return ![x,y,z,w]

theorem facts (ha : Function.Injective a) :
    a 1 ≠ a 0 ∧ a 2 ≠ a 0 ∧ a 2 ≠ a 1 ∧ a 3 ≠ a 0 ∧ a 3 ≠ a 1 ∧ a 3 ≠ a 2 :=
  ⟨ha.ne (by decide),ha.ne (by decide),ha.ne (by decide),
   ha.ne (by decide),ha.ne (by decide),ha.ne (by decide)⟩

theorem read_all (ha : Function.Injective a) (clear : ∀ i, t (a i) = none) :
    Four.read o a t = (do let w ← words o; pure (w,all o t a w)) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := facts a ha
  have y (x : W) := (other o t _ _ x h₁).trans (clear 1)
  have z (x y : W) : put o (put o t (a 0) x) (a 1) y (a 2) = none := by
    rw [other _ _ _ _ _ h₃,other _ _ _ _ _ h₂,clear]
  have w (x y z : W) : prep o t a x y z (a 3) = none := by
    rw [prep,other _ _ _ _ _ h₆,other _ _ _ _ _ h₅,other _ _ _ _ _ h₄,clear]
  simp only [Four.read,fresh o t _ (clear 0),bind_assoc,pure_bind,words]
  apply congrArg (Bind.bind o.fresh)
  funext x
  simp only [fresh o _ _ (y x),bind_assoc,pure_bind]
  apply congrArg (Bind.bind o.fresh)
  funext b
  simp only [fresh o _ _ (z x b),bind_assoc,pure_bind]
  apply congrArg (Bind.bind o.fresh)
  funext c
  unfold prep at w
  rw [fresh o _ _ (w x b c),bind_assoc]
  simp only [pure_bind]
  rfl

theorem read_three (ha : Function.Injective a) (clear : ∀ i, t (a i) = none) :
    SharpDisplay.three o a t =ᵈ (do let w ← words o; pure (prep o t a (w 0) (w 1) (w 2))) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := facts a ha
  have y (x : W) := (other o t _ _ x h₁).trans (clear 1)
  have z (x y : W) : put o (put o t (a 0) x) (a 1) y (a 2) = none := by
    rw [other _ _ _ _ _ h₃,other _ _ _ _ _ h₂,clear]
  simp only [SharpDisplay.three,fresh o t _ (clear 0),bind_assoc,pure_bind,words]
  apply EvalDistEq.bind_right
  intro x
  simp only [fresh o _ _ (y x),bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro b
  simp only [fresh o _ _ (z x b),bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro c
  exact (EvalDistEq.bind_const o.fresh (pure (prep o t a x b c))).symm

theorem stored (ha : Function.Injective a) (w : Fin 4 → W) :
    ∀ i, all o t a w (a i) = some (w i) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := facts a ha
  intro i
  fin_cases i
  · exact (other o _ _ _ _ h₄.symm).trans ((other o _ _ _ _ h₂.symm).trans
      ((other o _ _ _ _ h₁.symm).trans (same o _ _ _)))
  · exact (other o _ _ _ _ h₅.symm).trans ((other o _ _ _ _ h₃.symm).trans (same o _ _ _))
  · exact (other o _ _ _ _ h₆.symm).trans (same o _ _ _)
  · exact same o _ _ _
end

end CredProofs.Security.Concrete.Writes
