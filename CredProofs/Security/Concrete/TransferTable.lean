import CredProofs.Security.Concrete.HeldView

/-! App. E.B. Rebuilding returns the prior table unchanged on contact. The marking operation distinguishes that case from an ordinary refusal. -/
namespace CredProofs.Security.Concrete.TransferTable
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
open Concrete.Triad Model
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Kept Concrete.Writes
variable (s : Inputs K N D G B F Sig X) (pm : Bool)
local notation "cache" => Cache K N D G F
local notation "o" => oracle K N D G F

open Concrete.HeldView
variable (pk : K) (n : N) (t : Cache K N D G F)

def keys (p : Submitted K N D G B) := (row s pm p).map Prod.fst

def hit (p : Submitted K N D G B) :=
  (keys s pm p).any (fun a => (t a).isSome)

def fromWire (p : Submitted K N D G B) :=
  let := (o).equal
  Visible.install t p (row s pm p)

def deliver (p : Submitted K N D G B) : Option (Submitted K N D G B) × cache :=
  (some p,write s pm t p)

theorem wire (p : Submitted K N D G B) :
    fromWire s pm t p =
      if hit s pm t p then (none,t) else deliver s pm t p := by
  simp only [fromWire,Visible.install,hit,keys,List.any_map,Function.comp_def,deliver,write,put]

def restore (v : Option (Option (Submitted K N D G B) × cache)) :=
  v.getD (none,t)

theorem refresh (p : Submitted K N D G B) :
    fromWire s pm t p = restore t (mark t (keys s pm) (deliver s pm t p)) := by
  rw [wire]
  unfold restore mark deliver hit
  dsimp only
  split <;> rfl

theorem included (p : Submitted K N D G B) {a : Query K N D G F}
    (mem : a ∈ keys s pm p) :
    ∃ i, address s p.1 i = a ∧ (i = 2 → pm = true) := by
  cases pm <;> simp only [keys,row,cells,Bool.false_eq_true,ite_false,ite_true,List.append_nil,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl|rfl
    · exact ⟨0,rfl,by decide⟩
    · exact ⟨1,rfl,by decide⟩
  · simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,
      List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨0,rfl,fun _ => rfl⟩
    · exact ⟨1,rfl,fun _ => rfl⟩
    · exact ⟨2,rfl,fun _ => rfl⟩

abbrev Seen (K N D G B F : Type) := Report (Submitted K N D G B) (Cache K N D G F)
abbrev Return (K N D G B F : Type) := Option (Submitted K N D G B) × Cache K N D G F

def record (z : Return K N D G B F) : Seen K N D G B F :=
  match z.1 with
  | none => refusal z.2
  | some p => ⟨some p,z.2,some (decision s pm pk n p.1 p.2),z.2⟩

def stopped (p : Submitted K N D G B) := record s pm pk n (fromWire s pm t p)

theorem observed (p : Submitted K N D G B) :
    Visible.visible (assess s pm pk n) (fromWire s pm t p) = pure (stopped s pm pk n t p) := by
  rw [stopped,wire]
  split
  · rfl
  · exact HeldView.visible _ _ _ _ _ _

theorem finite_write {A : Type} (eq : DecidableEq A) (u : Table A Word)
    (hu : Oracle.consistent u) (l : List (A × Word)) :
    Oracle.consistent (l.foldl (fun x z => Function.update x z.1 (some z.2)) u) := by
  induction l generalizing u with
  | nil => exact hu
  | cons z zs ih =>
    apply ih
    apply Set.Finite.subset (hu.insert z.1)
    intro a ha
    by_cases h : a = z.1
    · exact .inl h
    · simp only [Set.mem_ofPred,Function.update_of_ne h] at ha
      exact .inr ha

end

end CredProofs.Security.Concrete.TransferTable
