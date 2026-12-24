import CredProofs.Security.Concrete.Uniform
import CredProofs.Security.Honest.Responses
import CredProofs.Security.Concrete.NativePair

/-! App. C and E. Compare the packed uniform tape to the componentwise scalar draws used in the refusal calculation. -/
namespace CredProofs.Security.Concrete.FieldDraws
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Lemmas.Probability.Independent
noncomputable section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

theorem vector (X : Type) [Fintype X] [Nonempty X] (n : Nat) :
    draw (Fin n → X) =ᵈ independent n (X:=fun _ => X) (fun _ => draw X) := by
  induction n with
  | zero =>
    rw [independent]
    have eq : (draw (Fin 0 → X)) = (do let _ ← draw (Fin 0 → X); pure (fun i => Fin.elim0 i)) := by
      conv_lhs => rw [← bind_pure (draw (Fin 0 → X))]
      exact congrArg (Bind.bind _) (funext fun x => congrArg pure (Subsingleton.elim _ _))
    exact eq ▸ EvalDistEq.bind_const _ _
  | succ n ih =>
    let : SampleableType X := SampleableType.ofFintype X
    let : SampleableType (Fin n → X) := SampleableType.ofFintype _
    let : SampleableType (Fin (n+1) → X) := SampleableType.ofFintype _
    let f := fun (x : X) (y : Fin n → X) => Fin.cases (motive:=fun _ => X) x y
    have bij : Function.Bijective (Function.uncurry f) := by
      let g := fun k : Fin (n+1) → X => (k 0,fun j : Fin n => k j.succ)
      refine Function.bijective_iff_has_inverse.mpr ⟨g,?_,?_⟩
      · rintro ⟨a,b⟩; rfl
      · intro k; funext i; cases i using Fin.cases <;> rfl
    rw [draw_succ]
    refine (SampleableType.evalDistEq_uniformSample_pair_of_bijective (f:=f) bij).symm.trans ?_
    apply EvalDistEq.bind_right
    intro x
    rw [map_eq_bind_pure_comp]
    exact ih.bind (fun _ => EvalDistEq.rfl)

theorem product (p : Law X) (q : Law Y) (hp : draw X =ᵈ p) (hq : draw Y =ᵈ q) :
    draw (X × Y) =ᵈ (do let x ← p; let y ← q; pure (x,y)) := by
  refine (Uniform.split X Y).trans ?_
  exact hp.bind (fun x => hq.bind (fun y => EvalDistEq.rfl))

theorem responses :
    draw (BBS.Response Fr 2) =ᵈ Honest.Responses.masks (draw Fr) 2 := by
  have h := product _ _ (vector Fr 5) (vector Fr 2)
  have f := product _ _ (show draw Fr =ᵈ _ from EvalDistEq.rfl) h
  have g := product _ _ (show draw Fr =ᵈ _ from EvalDistEq.rfl) f
  have x := product _ _ (show draw Fr =ᵈ _ from EvalDistEq.rfl) g
  simp only [bind_assoc,pure_bind] at x
  exact x

theorem mask :
    draw (Pseudonym.Open Fr) =ᵈ Schemes.Honest.masks (draw Fr) := by
  let pair := (do let x ← draw Fr; let y ← draw Fr; pure (x,y) : Law (Fr × Fr))
  have h (n : Nat) :
      independent n (X:=fun _ => Fr × Fr) (fun _ => draw (Fr × Fr)) =ᵈ
      independent n (X:=fun _ => Fr × Fr) (fun _ => pair) := by
    induction n with
    | zero => simp only [independent]; exact EvalDistEq.rfl
    | succ n ih =>
      rw [draw_succ,draw_succ]
      exact (Uniform.split Fr Fr).bind (fun x => ih.map _)
  exact (vector (Fr × Fr) 2).trans (h 2)

theorem right (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    Prod.snd <$> draw (X × Y) =ᵈ draw Y := by
  have eq := (Uniform.split X Y).map Prod.snd
  simp only [map_bind,map_pure,bind_pure] at eq
  exact eq.trans (EvalDistEq.bind_const _ _)

theorem tail :
    (fun z : NativePair.Tape => z.2.2) <$> draw NativePair.Tape =ᵈ
      Schemes.Honest.masks (draw Fr) := by
  rw [show (fun z : NativePair.Tape => z.2.2) = Prod.snd ∘ Prod.snd from rfl,comp_map]
  exact ((right _ _).map _).trans ((right _ _).trans mask)

end

end CredProofs.Security.Concrete.FieldDraws
