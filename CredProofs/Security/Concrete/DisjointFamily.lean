import CredProofs.Security.Concrete.NativeRead

/-! §VII.A. DATE at signed index one and the polynomial on indices two and three. The native queries keep their complete context and digest. -/
namespace CredProofs.Security.Concrete.DisjointFamily
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
variable (s : Setup G)

abbrev Frame (K N D G : Type) := Front K N D Fr G 3
abbrev Opens := Fin 3 → Fr
def commitsAt (m : Vector6) (ρ : Opens) := Relations.commitments s.g s.h disjoint.positions m ρ
def polynomial (m : Vector6) := (m 2 + s.z * m 3) • s.scope

def date (f : Frame K N D G) (p : Proof G) : DateKey K N D G :=
  Date.payload f.context f.digest f.nonce 0 40176 (f.commitments disjoint.date) s.g s.h p.date
def pm (f : Frame K N D G) (p : Proof G) : PMKey K N D G :=
  Pseudonym.payload f.context f.digest f.nonce s.g s.h s.scope s.z
    (f.commitments ∘ disjoint.coefficients) p.nym p.pm

/-- Each sibling agrees on its own complete query. Other fields may differ. -/
structure Pairs (f : Frame K N D G) (p : Proof G) where
  fd : Frame K N D G
  fp : Frame K N D G
  a : Proof G
  b : Proof G
  u : Word
  v : Word
  w : Word
  y : Word
  d0 : Date.accepts 0 40176 (f.commitments disjoint.date) s.g decode u p.date
  d1 : Date.accepts 0 40176 (fd.commitments disjoint.date) s.g decode v a.date
  p0 : Pseudonym.accepts decode w s.g s.h s.scope s.base s.z
    (f.commitments ∘ disjoint.coefficients) p.nym p.pm
  p1 : Pseudonym.accepts decode y s.g s.h s.scope s.base s.z
    (fp.commitments ∘ disjoint.coefficients) b.nym b.pm
  dateEq : date s f p = date s fd a
  pmEq : pm s f p = pm s fp b
  firstNe : Readers.compatible (decode (F:=Fr)) u v
  secondNe : Readers.compatible (decode (F:=Fr)) w y

def goodAt (C : Fin 3 → G) (nym : G) (r : Part) : Prop :=
  Date.explains s.g s.h (C disjoint.date) 0 40176 r.range ∧
  Pseudonym.image s.g s.h s.scope s.z r.coefficients = (C ∘ disjoint.coefficients,nym)

theorem qualified (f : Frame K N D G) (p : Proof G) (h : Pairs s f p) :
    goodAt s f.commitments p.nym (read p h.a h.b) := by
  obtain ⟨fd,fp,a,b,u,v,w,y,ad,bd,pm₁,pm₂,ha,hb,da,db⟩ := h
  dsimp only
  have ea := congrArg (fun z : DateKey K N D G => z.2.2.2.2.2) ha
  change (f.commitments disjoint.date,Date.first s.g s.h p.date) =
    (fd.commitments disjoint.date,Date.first s.g s.h a.date) at ea
  have eb := congrArg (fun z : PMKey K N D G => z.2.2.2) hb
  change (f.commitments ∘ disjoint.coefficients,p.nym,
    Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ disjoint.coefficients) p.nym p.pm) =
    (fp.commitments ∘ disjoint.coefficients,b.nym,
    Pseudonym.first s.g s.h s.scope s.z (fp.commitments ∘ disjoint.coefficients) b.nym b.pm) at eb
  obtain ⟨pos,eq⟩ := Prod.mk.inj ea
  obtain ⟨C,e⟩ := Prod.mk.inj eb
  obtain ⟨nym,first⟩ := Prod.mk.inj e
  have first' : Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ disjoint.coefficients)
      p.nym p.pm = Pseudonym.first s.g s.h s.scope s.z (f.commitments ∘ disjoint.coefficients)
      p.nym b.pm := by rw [first,C,nym]
  have comp : Date.compatible 0 40176 (f.commitments disjoint.date) s.g s.h p.date a.date :=
    ⟨ad.1,by rw [pos]; exact bd.1,eq,by rw [ad.2,bd.2]; exact da⟩
  have diff : p.pm.1 ≠ b.pm.1 := by rw [pm₁.2.2,pm₂.2.2]; exact db
  exact (fun h => ⟨h.1,h.2.1⟩) (Predicates.Family.reconcile disjoint f.commitments 0 40176
    s.g s.h s.scope s.z p.nym p.date a.date p.pm b.pm comp first' diff)
end

end CredProofs.Security.Concrete.DisjointFamily
