import CredProofs.Applied.RouteSearch
import CredProofs.Lemmas.Probability.Independent
import CredProofs.Lemmas.Probability.Expectation
import CredProofs.Lemmas.Probability.Bind

/-! Marginals of the reply tape and the independent local searches. -/
namespace CredProofs.Applied.Route
open Security.Concrete
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Slots Lemmas.Probability.Independent Lemmas.Probability.Expectation
open scoped Classical
noncomputable section

theorem draws {X : Type} (n : Nat) (p : Fin n → Law X) :
    Fin.mOfFn n p = independent n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Fin.mOfFn_succ_eq_map_pair,draw_succ,ih]
    simp only [map_bind,map_pure]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro x _
    rw [map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro y _
    dsimp only [Function.comp_def]
    congr 1

theorem prefixLaw {X : Type} (n : Nat) (p : Fin (n+1) → Law X) :
    cut <$> independent (n+1) p =ᵈ independent n (cut p) := by
  induction n with
  | zero =>
    rw [map_eq_bind_pure_comp]
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (independent 1 p) (independent 0 (cut p)))
    refine EvalDistEq.bind_right _ fun a => ?_
    have e : cut a = (fun i : Fin 0 => (Fin.elim0 i : X)) := funext fun i => Fin.elim0 i
    simp only [Function.comp_def,e,independent]
    exact EvalDistEq.rfl
  | succ n ih =>
    rw [draw_succ,draw_succ (n := n) (cut p),map_bind]
    refine EvalDistEq.bind_right _ fun x => ?_
    have e (y : Fin (n+1) → X) :
        cut (Fin.cases (motive := fun _ => X) x y) =
        Fin.cases (motive := fun _ => X) x (cut y) := by
      funext i
      cases i using Fin.cases <;> rfl
    have r := (ih (fun i => p i.succ)).map (Fin.cases (motive := fun _ => X) x)
    simp only [Functor.map_map,e] at r ⊢
    exact r

theorem replies_prefix {X : Type} (n : Nat) (p : Law X) :
    cut <$> ProbComp.sampleIID (n+1) p =ᵈ ProbComp.sampleIID n p := by
  unfold ProbComp.sampleIID
  rw [draws,draws]
  exact prefixLaw n (fun _ => p)

variable {A I R S T N P Q E F : Type} {q : Nat}
variable (f : Protocol A I R N P E 3) (g : Protocol A I R N Q F 2) (π : P → Q)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R)) (nonce : Law N)
  (o : Oracle A Word)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

def earlier (z : (big).Trial) (i : Fin 2) : Option Q :=
  (peers f d pre nonce o z.1.2 z.2 i.castSucc).map π

theorem peerLaw (h : Retains f g π) (sh : Word → Law (List Word))
    (x : (big).Context) (w : (big).Words) (ok : (big).accepts x ((big).run x w)) :
    ((fun a => earlier f π d pre nonce o ((x,(big).run x w),a)) <$>
      independent 3 ((big).find sh x w)) =ᵈ
      (peers g (project π d) pre nonce o ((small).run x (cut w)) <$>
        independent 2 ((small).find sh x (cut w))) := by
  let a := (big).find sh x w
  let b := (small).find sh x (cut w)
  let c (i : Fin 2) (z : (big).Attempt) :=
    (result f q i.castSucc ((big).run x w) z).map π
  let e (i : Fin 2) (z : (small).Attempt) :=
    result g q i ((small).run x (cut w)) z
  let v (i : Fin 2) := e i <$> b i
  have r := (prefixLaw 2 a).map (fun z i => c i (z i))
  have p := map_coords (S := fun _ => (big).Attempt) (Y := fun _ => Option Q)
    (cut a) v c fun i => by
      change ((fun a => (result f q i.castSucc ((big).run x w) a).map π) <$>
        (big).find sh x w i.castSucc) =ᵈ _
      erw [replies f g π d pre nonce o h sh x w ok i]
      exact EvalDistEq.rfl
  have t := map_coords (S := fun _ => (small).Attempt) (Y := fun _ => Option Q)
    b v e fun _ => EvalDistEq.rfl
  rw [Functor.map_map] at r
  exact r.trans (p.trans t.symm)

end
end CredProofs.Applied.Route
