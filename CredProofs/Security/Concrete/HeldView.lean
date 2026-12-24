import CredProofs.Security.Concrete.Kept
import CredProofs.Security.Concrete.Writes

/-! App. E.B. A released record includes the submitted words and both tables. Verification checks the actual cached replies and never appends an omitted PM query. -/
namespace CredProofs.Security.Concrete.HeldView
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
open Concrete.Triad Model
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Kept Concrete.Writes
variable (s : Inputs K N D G B F Sig X) (pm : Bool)
local notation "cache" => Cache K N D G F
local notation "o" => oracle K N D G F

open scoped Classical in
def decision (pk : K) (n : N) (p : Packet K N D G B) (w : Words) : Bool :=
  let f := p.header
  let z := p.family
  decide (context s pk n f ∧ s.verify f p.body (w 0) ∧
    Date.accepts 0 40176 (f.commitments overlap.date) s.g decode (w 1) z.date ∧
    (if pm then Pseudonym.accepts decode (w 2) s.g s.h s.scope s.base s.z
      (f.commitments ∘ overlap.coefficients) z.nym z.pm else True))

def assess (pk : K) (n : N) (p : Submitted K N D G B) (t : cache) :
    Law (Bool × cache) := do
  let a := address s p.1
  let (x,u) ← (o).step t (a 0)
  let (y,v) ← (o).step u (a 1)
  if pm then
    let (z,b) ← (o).step v (a 2)
    pure (decision s pm pk n p.1 ![x,y,z],b)
  else pure (decision s pm pk n p.1 ![x,y,0],v)

def write (t : cache) (p : Submitted K N D G B) :=
  (row s pm p).foldl (fun u c => put o u c.1 c.2) t

theorem stored (t : cache) (p : Submitted K N D G B) :
    let a := address s p.1
    let u := write s pm t p
    u (a 0) = some (p.2 0) ∧ u (a 1) = some (p.2 1) ∧
    (pm = true → u (a 2) = some (p.2 2)) := by
  have hi := Triad.injective s p.1
  have ab := hi.ne (show (0:Fin 3) ≠ 1 by decide)
  have ac := hi.ne (show (0:Fin 3) ≠ 2 by decide)
  have bc := hi.ne (show (1:Fin 3) ≠ 2 by decide)
  cases pm <;> simp [write,row,cells,other _ _ _ _ _ ab,other _ _ _ _ _ ac,
    other _ _ _ _ _ bc,same]

theorem replay (pk : K) (n : N) (p : Submitted K N D G B) (t : cache) :
    assess s pm pk n p (write s pm t p) =
      pure (decision s pm pk n p.1 p.2,write s pm t p) := by
  obtain ⟨a,b,c⟩ := stored s pm t p
  have e : ![p.2 0,p.2 1,p.2 2] = p.2 := by funext i; fin_cases i <;> rfl
  cases pm
  · simp only [assess,Oracle.step,Oracle.lookup,a,b,pure_bind,Bool.false_eq_true,ite_false]
    rfl
  · simp only [assess,Oracle.step,Oracle.lookup,a,b,c rfl,pure_bind,ite_true,e]

def released (pk : K) (n : N) (p : Submitted K N D G B) (t : cache) :
    Report (Submitted K N D G B) cache :=
  ⟨some p,write s pm t p,some (decision s pm pk n p.1 p.2),write s pm t p⟩

theorem visible (pk : K) (n : N) (p : Submitted K N D G B) (t : cache) :
    Visible.visible (assess s pm pk n) (some p,write s pm t p) =
      pure (released s pm pk n p t) := by
  simp only [Visible.visible,replay,pure_bind,released]
end

end CredProofs.Security.Concrete.HeldView
