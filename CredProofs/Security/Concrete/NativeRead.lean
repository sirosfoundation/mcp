import CredProofs.Security.Concrete.NativePair
import CredProofs.Security.Predicates.Family
import CredProofs.Schemes.Readers

/-! §VII.A. The native reader uses only the submitted proofs and siblings at the same two public payloads. -/
namespace CredProofs.Security.Concrete.NativeRead
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.NativePair
variable (s : Setup G)

structure Part where
  range : (Nat × Fr) ⊕ (Fr × Fr)
  coefficients : Pseudonym.Open Fr

def read (p datePeer pmPeer : Proof G) : Part :=
  ⟨Date.read 0 40176 p.date datePeer.date, Pseudonym.recover p.pm pmPeer.pm⟩

def good (C : Fin 2 → G) (nym : G) (r : Part) : Prop :=
  Date.explains s.g s.h (C overlap.date) 0 40176 r.range ∧
  Pseudonym.image s.g s.h s.scope s.z r.coefficients = (C ∘ overlap.coefficients,nym)

def dateOK (f : Header K N D G) (p : Proof G) (w : Word) : Prop :=
  Date.accepts 0 40176 (f.commitments overlap.date) s.g decode w p.date

def pmOK (f : Header K N D G) (p : Proof G) (w : Word) : Prop :=
  Pseudonym.accepts decode w s.g s.h s.scope s.base s.z
    (f.commitments ∘ overlap.coefficients) p.nym p.pm

theorem qualified (f fd fp : Header K N D G) (p a b : Proof G) (u v w y : Word)
    (date : dateOK s f p u) (date' : dateOK s fd a v)
    (pm : pmOK s f p w) (pm' : pmOK s fp b y)
    (ha : dateKey s f p = dateKey s fd a) (hb : pmKey s f p = pmKey s fp b)
    (da : Readers.compatible (decode (F:=Fr)) u v)
    (db : Readers.compatible (decode (F:=Fr)) w y) :
    good s f.commitments p.nym (read p a b) := by
  have ea := congrArg (fun z : DateKey K N D G => z.2.2.2.2.2) ha
  change (f.commitments overlap.date,Date.first s.g s.h p.date) =
    (fd.commitments overlap.date,Date.first s.g s.h a.date) at ea
  have eb := congrArg (fun z : PMKey K N D G => z.2.2.2) hb
  change (f.commitments ∘ overlap.coefficients,p.nym,
    Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ overlap.coefficients) p.nym p.pm) =
    (fp.commitments ∘ overlap.coefficients,b.nym,
    Pseudonym.first s.g s.h s.scope s.z (fp.commitments ∘ overlap.coefficients) b.nym b.pm) at eb
  obtain ⟨pos,eq⟩ := Prod.mk.inj ea
  obtain ⟨C,e⟩ := Prod.mk.inj eb
  obtain ⟨nym,first⟩ := Prod.mk.inj e
  have first' : Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ overlap.coefficients)
      p.nym p.pm = Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ overlap.coefficients)
      p.nym b.pm := by rw [first,C,nym]
  have comp : Date.compatible 0 40176 (f.commitments overlap.date) s.g s.h p.date a.date :=
    ⟨date.1,by rw [pos]; exact date'.1,eq,by rw [date.2,date'.2]; exact da⟩
  have diff : p.pm.1 ≠ b.pm.1 := by rw [pm.2.2,pm'.2.2]; exact db
  obtain ⟨h₁,h₂,_⟩ := Predicates.Family.reconcile overlap f.commitments 0 40176
    s.g s.h s.scope s.z p.nym p.date a.date p.pm b.pm comp first' diff
  exact ⟨h₁,h₂⟩

end

end CredProofs.Security.Concrete.NativeRead
