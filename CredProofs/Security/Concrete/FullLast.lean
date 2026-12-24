import CredProofs.Security.Concrete.FullFrame
import CredProofs.Security.Concrete.ChosenAnswers

/-! App. E.C. The pseudonym component refuses before reading on a zero mask. The real query uses the current cache. -/
namespace CredProofs.Security.Concrete.FullLast
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (t : Last G N D) (f : Header3 G N D) (y : G)
local notation "o₄" => pmOracle G N D
local notation "D₄" => f.commitments ∘ overlap.coefficients
abbrev Mask := Pseudonym.Open Fr

def valid (v : Mask) :=
  Pseudonym.image s.g s.h s.scope s.z v = (D₄,y)

def reply (v a : Mask) (w : Word) : PM := Pseudonym.respond a v (decode w)
def tag (v a : Mask) := addr4 s f y (Pseudonym.respond a v 0)
def route (w : Word) (p : PM) := Lookup.coin t (addr4 s f y p) w
def allowed (a : Mask) := (Pseudonym.image s.g s.h s.scope s.z a).2 ≠ 0

open scoped Classical in
def record (p : PM) (w : Word) : LastPart G N D :=
  if (Pseudonym.first s.g s.h s.scope s.z (D₄) y p).2 ≠ 0 then
    (some p,Writes.put o₄ t (addr4 s f y p) w)
  else (none,t)

open scoped Classical in
def read (v a : Mask) : Law (LastPart G N D) :=
  if allowed s a then (do
    let (w,u) ← (o₄).step t (tag s f y v a)
    return (some (reply v a w),u))
  else pure (none,t)

def program (v : Mask) := draw Mask >>= read s t f y v
def simulator := do
  let w ← word
  let a ← draw Mask
  return record s t f y (decode w,a) w

def resolved (v a : Mask) (w : Word) := reply v a (Lookup.coin t (tag s f y v a) w)
def output (w : Word) (p : PM) := record s t f y p (route s t f y w p)

variable (v a : Mask)
theorem first (h : valid s f y v) (c : Fr) :
    Pseudonym.first s.g s.h s.scope s.z (D₄) y (Pseudonym.respond a v c) =
      Pseudonym.image s.g s.h s.scope s.z a := by
  have eq := Security.Honest.Mask.first s.g s.h s.scope s.z a v c
  rw [h] at eq
  exact eq

theorem aligned (w : Word) (h : valid s f y v) :
    addr4 s f y (reply v a w) = tag s f y v a := by
  simp only [tag,reply,addr4,Pseudonym.payload,first s f y v a h]

open scoped Classical in
theorem record_real (w : Word) (h : valid s f y v) :
    record s t f y (reply v a w) w =
      if allowed s a then (some (reply v a w), Writes.put o₄ t (tag s f y v a) w)
      else (none,t) := by
  rw [record,aligned s f y v a w h]
  simp only [reply,first s f y v a h]
  by_cases pass : allowed s a
  · have yes : (Pseudonym.image s.g s.h s.scope s.z a).2 ≠ 0 := pass
    rw [ite_eq_left yes,ite_eq_left pass]
  · have no : ¬ (Pseudonym.image s.g s.h s.scope s.z a).2 ≠ 0 := pass
    rw [ite_eq_right no,ite_eq_right pass]

theorem actual (h : valid s f y v) :
    read s t f y v a =ᵈ (do let w ← word; return output s t f y w (resolved s t f y v a w)) := by
  unfold read
  split
  · rename_i ok
    refine ((Lookup.single (o₄).equal t _).bind_left _).trans ?_
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro w
    rw [output,route,resolved,aligned s f y v a _ h,record_real s t f y v a _ h,ite_eq_left ok]
    exact EvalDistEq.rfl
  · rename_i fail
    refine EvalDistEq.trans (EvalDistEq.bind_const word _).symm ?_
    apply EvalDistEq.bind_right
    intro w
    rw [output,route,resolved,aligned s f y v a _ h,record_real s t f y v a _ h,ite_eq_right fail]
end

end CredProofs.Security.Concrete.FullLast
