import CredProofs.Security.Concrete.FamilyTape
import CredProofs.Security.Concrete.Triad
import CredProofs.Schemes.Comparison

/-! App. E.B. Forget the PM component entirely for DATE alone. With overlap retain both proofs and full replies on the same commitment vector. -/
namespace CredProofs.Security.Concrete.Kept
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
open Concrete.Triad Model
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]

abbrev DatePart (G : Type) := Date.Transcript Fr G 15
def OptionalPart : Bool → Type
  | false => Unit
  | true => (Fr × Pseudonym.Open Fr) × Word
abbrev Retained (G : Type) (pm : Bool) :=
  Visible.Atom G (DatePart G) (OptionalPart pm) Word

def capture (pm : Bool) (C : Fin 2 → G) (p : Proof G) (w : Words) : Retained G pm :=
  ⟨C,(p.date,w 1),match pm with | true => (p.pm,w 2) | false => ()⟩

def restore (pm : Bool) (y : G) (a : Retained G pm) : Proof G :=
  match pm, a with
  | false, z => ⟨z.date.1,0,0⟩
  | true, z => ⟨z.date.1,y,z.pm.1⟩

def replies (pm : Bool) (a : Retained G pm) (w : Word) : Words :=
  match pm, a with
  | false, z => ![w,z.date.2,0]
  | true, z => ![w,z.date.2,z.pm.2]

def hide (pm : Bool) (y : G) := if pm then y else 0
def guard (pm : Bool) (e : Prop) := pm = true → e

variable (s : Setup G) (pm : Bool)
open scoped Classical in
def take (C : Fin 2 → G) (p : Proof G) (w : Words) : Option (Retained G pm) :=
  if guard pm (FamilyTape.late s C p) then some (capture pm C p w) else none

def actual (m : Vector6) (ρ : Opening) (v : Tape) (w : Words) :=
  take s pm (commits s m ρ) (answer s m ρ v (decode (w 1)) (decode (w 2))) w

def dummy (nym : G) (ρ : Opening) (v : Tape) (w : Words) :=
  let C := FamilyTape.front s.h ρ
  take s pm C (FamilyTape.build s.h C nym (decode (w 1)) (decode (w 2)) v) w

theorem public_part (nym : G) (ρ : Opening) (v : Tape) (w : Words) :
    dummy s pm nym ρ v w = dummy s pm (hide pm nym) ρ v w := by
  cases pm
  · simp [dummy,take,guard,capture,FamilyTape.build]
  · rfl

def words : Law Words := do
  let a ← word
  let b ← word
  let c ← word
  pure ![a,b,c]

def frontLaw {Z : Type} (f : Opening → Tape → Words → Z) : Law Z := do
  let w ← words
  let v ← draw (Opening × Tape)
  pure (f v.1 v.2 w)

def strip (pm : Bool) (pkt : Packet K N D G B) (w : Words) : Submitted K N D G B :=
  let a := capture pm pkt.header.commitments pkt.family w
  (⟨pkt.header,pkt.body,restore pm pkt.family.nym a⟩,replies pm a (w 0))

omit [Module Fr G] in
theorem capture_strip (pkt : Packet K N D G B) (w : Words) :
    let z := strip pm pkt w
    capture pm z.1.header.commitments z.1.family z.2 =
      capture pm pkt.header.commitments pkt.family w := by cases pm <;> rfl

def cells {A : Type} (pm : Bool) (a : Fin 3 → A) (w : Words) :=
  [(a 0,w 0),(a 1,w 1)] ++ if pm then [(a 2,w 2)] else []

def row (u : Inputs K N D G B F Sig X) (pm : Bool) (pkt : Submitted K N D G B) :=
  cells pm (address u pkt.1) pkt.2

theorem row_strip (u : Inputs K N D G B F Sig X) (pkt : Packet K N D G B) (w : Words) :
    row u pm (strip pm pkt w) = cells pm (address u pkt) w := by cases pm <;> rfl
end

variable (pm : Bool)

theorem clean {A : Type} (t : Table A Word) (a : Fin 3 → A)
    (safe : ¬((cells pm a 0).map Prod.fst).any (fun i => (t i).isSome) = true) :
    t (a 0) = none ∧ t (a 1) = none ∧ (pm = true → t (a 2) = none) := by
  cases pm <;> simp [cells] at safe ⊢ <;> exact safe

end CredProofs.Security.Concrete.Kept
