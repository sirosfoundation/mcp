import CredProofs.Security.Concrete.FirstLaw
import CredProofs.Security.Concrete.LastLaw

/-! App. E.C. The wallet carries its own actual opening into the pseudonym step. Keep the entire preparation, both component outputs and both tables. -/
namespace CredProofs.Security.Concrete.FullJoin
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m
variable (u : Last G N D)
open Concrete.FullFirst
local notation "run₃" => FullFirst.program s k m secret sig n t
local notation "see₃" => FullFirst.read s k m secret sig n t
local notation "part₃" => response s k m secret sig n

def continueWith (p : FirstPart G N D) (last : Law (LastPart G N D)) :
    Law (Journal G N D) := do
  if p.2.1.isSome then return ⟨p.1,p.2,← last⟩
  return ⟨p.1,p.2,none,u⟩

def readyFront (v : SharpReply.Tape) := (part₃ v 0).front

def witness (m : Vector6) (v : SharpReply.Tape) : FullLast.Mask :=
  inputs m v.2.2.1

def display : Law (Journal G N D) := do
  let v ← draw SharpReply.Tape
  let p ← see₃ v
  continueWith u p (FullLast.program s u p.1.1 nym₀ (witness m v))

def observation := FullReport.report nym₀ (pack s) (check s k.val n) <$> display s k m secret sig n t u

theorem prepared (v : SharpReply.Tape) (p : FirstPart G N D)
    (h : possible (see₃ v) p) : p.1 = readyFront s k m secret sig n v := by
  dsimp only [FullFirst.read] at h
  split at h
  · simp only [possible,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at h
    obtain ⟨a,t',_,rfl⟩ := h
    rfl
  · exact congrArg Prod.fst (eq_of_mem_support_pure _ h)

theorem supports (v : SharpReply.Tape) (p : FirstPart G N D) (h : possible (see₃ v) p) :
    FullLast.valid s p.1.1 nym₀ (witness m v) := by
  rw [prepared s k m secret sig n t v p h]
  rfl

theorem append (K : Front3 G N D → Law (LastPart G N D))
    (h : ∀ f a, FullLast.valid s f.1 nym₀ a → FullLast.program s u f.1 nym₀ a =ᵈ K f) :
    display s k m secret sig n t u =ᵈ FullReport.display u (run₃) K := by
  simp only [display,FullReport.display,FullFirst.program,bind_assoc]
  apply EvalDistEq.bind_right
  intro v
  apply EvalDistEq.bind_congr_of_support
  rintro ⟨f,p,t'⟩ hp
  have eq := h f _ (supports s k m secret sig n t v _ hp)
  cases p with
  | none =>
    simp only [continueWith,Option.isSome_none,Bool.false_eq_true,ite_false]
    exact EvalDistEq.rfl
  | some a =>
    simp only [continueWith,Option.isSome_some,ite_true]
    exact eq.bind_left _

/- A proof device only. It never supplies the witness to the simulator. -/
open scoped Classical in
def commonLast (y : G) (f : Front3 G N D) : Law (LastPart G N D) :=
  if h : ∃ a, FullLast.valid s f.1 y a then FullLast.program s u f.1 y h.choose
  else pure (none,u)

theorem common :
    display s k m secret sig n t u =ᵈ FullReport.display u (run₃) (commonLast s u nym₀) := by
  apply append
  intro f a h
  have ex : ∃ v, FullLast.valid s f.1 nym₀ v := ⟨a,h⟩
  rw [commonLast,dite_eq_left ex]
  exact LastLaw.two _ _ _ _ _ _ h ex.choose_spec
end

end CredProofs.Security.Concrete.FullJoin
