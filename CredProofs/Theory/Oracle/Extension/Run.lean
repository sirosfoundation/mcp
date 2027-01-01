import CredProofs.Theory.Oracle.Extension.Profile
import CredProofs.Theory.Oracle.Tape

/-! Prefix commutation for every length of the verifier list. Even a repeated
last address preserves earlier replies, since all earlier keys are populated. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section
variable {A W I R S T N P Q E F : Type} {q m : Nat}

def cut {X : Type} {n : Nat} (a : Fin (n+1) → X) : Fin n → X := fun i => a i.castSucc

theorem update {X : Type} {n : Nat} (a : Fin (n+1) → X) (j : Fin n) (x : X) :
    cut (Function.update a j.castSucc x) = Function.update (cut a) j x := by
  funext k
  by_cases h : k = j
  · subst k; simp [cut]
  rw [Function.update_of_ne h]
  exact Function.update_of_ne (show k.castSucc ≠ j.castSucc from fun e => h (Fin.castSucc_injective _ e)) _ _

variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

def trim (z : (big).Cursor) : (small).Cursor := (cut z.1,z.2)

theorem one (w : (big).Words) (z : (big).Cursor) (j : Fin (q+m)) (a : A) :
    trim f g π d pre nonce o ((big).answer w z j.castSucc a) =
      (small).answer (cut w) (trim f g π d pre nonce o z) j a := by
  unfold trim Replay.answer
  dsimp only
  exact Prod.ext (update z.1 j (some a)) rfl

theorem prover (x : (big).Context) (w : (big).Words) :
    (small).prover x (cut w) = trim f g π d pre nonce o ((big).prover x w) := by
  let step (z : (big).Cursor) (i : Fin q) := match d.query x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1 with
    | none => z
    | some a => (big).answer w z (Fin.castAdd (m+1) i) a
  let old (z : (small).Cursor) (i : Fin q) := match d.query x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1 with
    | none => z
    | some a => (small).answer (cut w) z (Fin.castAdd m i) a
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
    · exact (one f g π d pre nonce o w z (Fin.castAdd m i) _).symm

def related (y : (big).Run) (z : (small).Run) : Prop :=
  z.1 = π y.1 ∧ z.2.1 = cut y.2.1 ∧
  ∀ i : Fin m, z.2.2 (g.key z.1 i) = y.2.2 (f.key y.1 i.castSucc)


def checkStep (w : (big).Words) (p : P) (z : (big).Cursor) (i : Fin (m+1)) :=
  (big).answer w z (Fin.natAdd q i) (f.key p i)

theorem filled (w : (big).Words) (p : P) (i : Fin (m+1))
    (l : List (Fin (m+1))) (z : (big).Cursor)
    (present : i ∈ l ∨ z.2.2 (f.key p i) ≠ none) :
    (l.foldl (checkStep f d pre nonce o w p) z).2.2 (f.key p i) ≠ none := by
  let := o.equal
  induction l generalizing z with
  | nil => exact present.resolve_left (by simp)
  | cons j l ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases same : f.key p i = f.key p j
    · exact Or.inr (by simp [checkStep,Replay.answer,same])
    · have ne : i ≠ j := fun eq => same (congrArg (f.key p) eq)
      simp only [List.mem_cons,ne,false_or] at present
      simpa only [checkStep,Replay.answer,Function.update_of_ne same] using present

variable (h : Retains f g π)
include h

theorem finish (w : (big).Words) (p : P) (z : (big).Cursor)
    (written : ∀ i : Fin m, z.2.2 (f.key p i.castSucc) ≠ none) :
    let a := checkStep f d pre nonce o w p z (Fin.last m)
    related f g π d pre nonce o (p,a.1,a.2.2) (π p,cut z.1,z.2.2) := by
  refine ⟨rfl,?_,?_⟩
  · funext i
    exact (Function.update_of_ne (show i.castSucc ≠ Fin.natAdd q (Fin.last m) by
      intro e
      exact i.isLt.ne (congrArg Fin.val e)) _ _).symm
  · intro i
    dsimp only
    rw [h.key]
    let := o.equal
    simp only [checkStep,Replay.answer]
    by_cases eq : f.key p i.castSucc = f.key p (Fin.last m)
    · obtain ⟨a,t⟩ := Option.ne_none_iff_exists'.mp (written i)
      rw [← eq,Function.update_self,t]
      rfl
    · exact (Function.update_of_ne eq _ z.2.2).symm

theorem run (x : (big).Context) (w : (big).Words) :
    related f g π d pre nonce o ((big).run x w) ((small).run x (cut w)) := by
  let z := (big).prover x w
  let p := d.send x.1.issuer x.1.state x.2.1 x.2.2 z.2.1
  let step := checkStep f d pre nonce o w p
  let old (a : (small).Cursor) (i : Fin m) :=
    (small).answer (cut w) a (Fin.natAdd q i) (g.key (π p) i)
  have commonFold (l : List (Fin m)) (a : (big).Cursor) :
      l.foldl old (trim f g π d pre nonce o a) =
        trim f g π d pre nonce o ((l.map Fin.castSucc).foldl step a) := by
    induction l generalizing a with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,← ih]
      unfold old step checkStep
      rw [h.key]
      exact congrArg (List.foldl _ · _) (one f g π d pre nonce o w a (Fin.natAdd q i) _).symm
  let ls := (List.finRange m).map Fin.castSucc
  let b := ls.foldl step z
  have written (i : Fin m) : b.2.2 (f.key p i.castSucc) ≠ none :=
    filled f d pre nonce o w p i.castSucc ls z
      (.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  unfold Replay.run
  rw [prover]
  change related f g π d pre nonce o
    (p,((List.finRange (m+1)).foldl step z).1,((List.finRange (m+1)).foldl step z).2.2)
    (π p,((List.finRange m).foldl old (trim f g π d pre nonce o z)).1,
      ((List.finRange m).foldl old (trim f g π d pre nonce o z)).2.2)
  rw [List.finRange_succ_last,List.foldl_append,commonFold]
  exact finish f g π d pre nonce o h w p b written

end
end CredProofs.ReplayExtension
