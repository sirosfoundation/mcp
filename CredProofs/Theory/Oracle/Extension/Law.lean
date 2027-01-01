import CredProofs.Theory.Oracle.Extension.Search
import CredProofs.Lemmas.Probability.Independent
import CredProofs.Lemmas.Probability.Expectation
import CredProofs.Lemmas.Probability.Bind

/-! Marginals of the reply tape and the independent local searches. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open Lemmas.Probability.Independent Lemmas.Probability.Expectation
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

variable {A W I R S T N P Q E F : Type} {q m : Nat}
variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

def earlier (z : (big).Trial) (i : Fin m) : Option Q :=
  (peers f d pre nonce o z.1.2 z.2 i.castSucc).map π

theorem countedLaw (h : Retains f g π) (sh : W → Law (List W))
    (x : (big).Context) (w : (big).Words) (ok : (big).accepts x ((big).run x w)) :
    ((fun a i => (earlier f π d pre nonce o ((x,(big).run x w),a) i,(a i.castSucc).2)) <$>
      independent (m+1) ((big).find sh x w)) =ᵈ
      ((fun a i => (peers g (project π d) pre nonce o ((small).run x (cut w)) a i,(a i).2)) <$>
        independent m ((small).find sh x (cut w))) := by
  let a := (big).find sh x w
  let b := (small).find sh x (cut w)
  let c (i : Fin m) (z : (big).Attempt) :=
    ((result f q i.castSucc ((big).run x w) z).map π,z.2)
  let e (i : Fin m) (z : (small).Attempt) :=
    (result g q i ((small).run x (cut w)) z,z.2)
  let v (i : Fin m) := e i <$> b i
  have r := (prefixLaw m a).map (fun z i => c i (z i))
  have p := map_coords (S := fun _ => (big).Attempt) (Y := fun _ => Option Q × Nat)
    (cut a) v c fun i => by
      change ((fun a => ((result f q i.castSucc ((big).run x w) a).map π,a.2)) <$>
        (big).find sh x w i.castSucc) =ᵈ _
      erw [countedReplies f g π d pre nonce o h sh x w ok i]
      exact EvalDistEq.rfl
  have t := map_coords (S := fun _ => (small).Attempt) (Y := fun _ => Option Q × Nat)
    b v e fun _ => EvalDistEq.rfl
  rw [Functor.map_map] at r
  exact r.trans (p.trans t.symm)

theorem peerLaw (h : Retains f g π) (sh : W → Law (List W))
    (x : (big).Context) (w : (big).Words) (ok : (big).accepts x ((big).run x w)) :
    ((fun a => earlier f π d pre nonce o ((x,(big).run x w),a)) <$>
      independent (m+1) ((big).find sh x w)) =ᵈ
      (peers g (project π d) pre nonce o ((small).run x (cut w)) <$>
        independent m ((small).find sh x (cut w))) := by
  have pair := (countedLaw f g π d pre nonce o h sh x w ok).map (fun v i => (v i).1)
  erw [Functor.map_map,Functor.map_map] at pair
  exact pair

end
end CredProofs.ReplayExtension
