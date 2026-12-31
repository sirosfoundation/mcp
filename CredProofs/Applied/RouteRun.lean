import CredProofs.Security.Concrete.Slots

/-! Drop the last verifier read, preserving every prover request. Both clients
run on the same initial phase, including its private successful log. -/
namespace CredProofs.Applied.Route
open Security.Concrete
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Slots
open scoped Classical
noncomputable section

variable {A I R S T N P Q E F : Type} {q : Nat}

def project (π : P → Q) (d : Slots.Client A I S T N P q) : Slots.Client A I S T N Q q :=
  ⟨d.coins, d.query, fun k s n t h => π (d.send k s n t h)⟩

structure Retains (f : Protocol A I R N P E 3) (g : Protocol A I R N Q F 2) (π : P → Q) : Prop where
  key : ∀ p (i : Fin 2), g.key (π p) i = f.key p i.castSucc
  nonce : ∀ p, g.session (π p) = f.session p
  start : ∀ k n p, f.mandatory k n p → g.mandatory k n (π p)
  test : ∀ k p (i : Fin 2) w, g.check k (π p) i w = f.check k p i.castSucc w
  fresh : ∀ p (i : Fin 2), f.key p i.castSucc ≠ f.key p 2

def cut {X : Type} {n : Nat} (a : Fin (n+1) → X) : Fin n → X := fun i => a i.castSucc

theorem update {X : Type} {n : Nat} (a : Fin (n+1) → X) (j : Fin n) (x : X) :
    cut (Function.update a j.castSucc x) = Function.update (cut a) j x := by
  funext k
  by_cases h : k = j
  · subst k; simp [cut]
  rw [Function.update_of_ne h]
  exact Function.update_of_ne (show k.castSucc ≠ j.castSucc from fun e => h (Fin.castSucc_injective _ e)) _ _

variable (f : Protocol A I R N P E 3) (g : Protocol A I R N Q F 2) (π : P → Q)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R)) (nonce : Law N)
  (o : Oracle A Word)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

def trim (z : (big).Cursor) : (small).Cursor := (cut z.1,z.2)

theorem one (w : (big).Words) (z : (big).Cursor) (j : Fin (q+2)) (a : A) :
    trim f g π d pre nonce o ((big).answer w z j.castSucc a) =
      (small).answer (cut w) (trim f g π d pre nonce o z) j a := by
  unfold trim Replay.answer
  dsimp only
  exact Prod.ext (update z.1 j (some a)) rfl

theorem prover (x : (big).Context) (w : (big).Words) :
    (small).prover x (cut w) = trim f g π d pre nonce o ((big).prover x w) := by
  let step (z : (big).Cursor) (i : Fin q) := match d.query x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1 with
    | none => z
    | some a => (big).answer w z (Fin.castAdd 3 i) a
  let old (z : (small).Cursor) (i : Fin q) := match d.query x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1 with
    | none => z
    | some a => (small).answer (cut w) z (Fin.castAdd 2 i) a
  suffices ∀ (l : List (Fin q)) (z : (big).Cursor),
      l.foldl old (trim f g π d pre nonce o z) = trim f g π d pre nonce o (l.foldl step z) from
    this (List.finRange q) (fun _ => none,[],x.1.table)
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons i l ih =>
    intro z
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    unfold old step
    dsimp only [trim]
    split
    · rfl
    · exact (one f g π d pre nonce o w z (Fin.castAdd 2 i) _).symm

def related (y : (big).Run) (z : (small).Run) : Prop :=
  z.1 = π y.1 ∧ z.2.1 = cut y.2.1 ∧
  ∀ i : Fin 2, z.2.2 (g.key z.1 i) = y.2.2 (f.key y.1 i.castSucc)

variable (h : Retains f g π)
include h

theorem finish (w : (big).Words) (p : P) (z : (big).Cursor) :
    let a := (big).answer w z (Fin.natAdd q (2 : Fin 3)) (f.key p 2)
    related f g π d pre nonce o (p,a.1,a.2.2) (π p,cut z.1,z.2.2) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    unfold Replay.answer
    exact (Function.update_of_ne (show i.castSucc ≠ Fin.natAdd q (2 : Fin 3) by
      intro e
      have u := congrArg Fin.val e
      change i.val = q + 2 at u
      exact (show i.val < q + 2 from i.isLt).ne u) _ _).symm
  · intro i
    dsimp only
    rw [h.key]
    let := o.equal
    simp only [Replay.answer]
    exact (Function.update_of_ne (h.fresh p i) _ z.2.2).symm

theorem run (x : (big).Context) (w : (big).Words) :
    related f g π d pre nonce o ((big).run x w) ((small).run x (cut w)) := by
  let z := (big).prover x w
  let p := d.send x.1.issuer x.1.state x.2.1 x.2.2 z.2.1
  let z₁ := (big).answer w z (Fin.natAdd q (0 : Fin 3)) (f.key p 0)
  let z₂ := (big).answer w z₁ (Fin.natAdd q (1 : Fin 3)) (f.key p 1)
  unfold Replay.run
  rw [prover]
  let a := (small).answer (cut w) (trim f g π d pre nonce o z) (Fin.natAdd q (0 : Fin 2)) (g.key (π p) 0)
  have first : a = trim f g π d pre nonce o z₁ := by
    unfold a
    rw [h.key]
    exact (one f g π d pre nonce o w z (Fin.natAdd q (0 : Fin 2)) _).symm
  have two : (small).answer (cut w) a (Fin.natAdd q (1 : Fin 2)) (g.key (π p) 1) =
      trim f g π d pre nonce o z₂ := by
    rw [first,h.key]
    exact (one f g π d pre nonce o w z₁ (Fin.natAdd q (1 : Fin 2)) _).symm
  let b := (small).answer (cut w) a (Fin.natAdd q (1 : Fin 2)) (g.key (π p) 1)
  change related f g π d pre nonce o ((big).run x w) (π p,b.1,b.2.2)
  unfold b
  rw [two]
  exact finish f g π d pre nonce o h w p z₂

end
end CredProofs.Applied.Route
