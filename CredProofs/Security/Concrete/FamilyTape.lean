import CredProofs.Security.Concrete.DateRepair
import CredProofs.Security.Concrete.Uniform

/-! §VII.A. One change of variables for the DATE randomizers and both ordered pseudonym responses. Public reconstruction also gives the real refusal test. -/
namespace CredProofs.Security.Concrete.FamilyTape
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G : Type} [AddCommGroup G] [Module Fr G]

variable (s : Setup G)

def blind (m : Vector6) (d : Fr) (ρ : Opening) : Opening :=
  ρ + fun i => m (overlap.positions i) * d

def front (h : G) (v : Opening) : Fin 2 → G := fun i => v i • h

theorem aligned (m : Vector6) (ρ : Opening) (d : Fr) (rel : d • s.h = s.g) :
    front s.h (blind m d ρ) = commits s m ρ := by
  funext i
  simp only [front,blind,Pi.add_apply,commits_unfold,Relations.commitments,add_smul,
    mul_smul,rel,add_comm]

def shift (m : Vector6) (ρ : Opening) (d a b : Fr) (t : Tape) : Tape :=
  (t.1 + DateRepair.offset (m 1) d,
   t.2.1 + DateRepair.responses (m 1) (ρ overlap.date) t.1 a,
   t.2.2 + b • inputs m ρ)

theorem injective (m : Vector6) (ρ : Opening) (d a b : Fr) :
    Function.Injective (shift m ρ d a b) := by
  rintro ⟨i,u,v⟩ ⟨j,r,w⟩ h
  simp only [shift,Prod.mk.injEq] at h
  have eq := add_right_cancel h.1
  subst j
  rw [add_right_cancel h.2.1,add_right_cancel h.2.2]

def build (h : G) (C : Fin 2 → G) (nym : G) (a b : Fr) (t : Tape) : Proof G :=
  ⟨DateRepair.build h (C overlap.date) t.1 t.2.1 a,nym,b,t.2.2⟩

def late (C : Fin 2 → G) (p : Proof G) : Prop :=
  (Pseudonym.first s.g s.h s.scope s.z (C ∘ overlap.coefficients) p.nym p.pm).2 ≠ 0

theorem packet (m : Vector6) (ρ : Opening) (d a b : Fr) (t : Tape)
    (rel : d • s.h = s.g) (ok : (m 1).val ≤ 40176) :
    build s.h (commits s m ρ) (Pseudonym.nym s.z s.scope m) a b (shift m ρ d a b t) =
      answer s m ρ t a b := by
  refine congrArg (fun z => Proof.mk z (Pseudonym.nym s.z s.scope m)
    (Pseudonym.respond t.2.2 (inputs m ρ) b)) ?_
  exact DateRepair.repair s.g s.h (m 1) (ρ overlap.date) d t.1 t.2.1 a rel ok

theorem gate (m : Vector6) (ρ : Opening) (a b : Fr) (t : Tape) :
    late s (commits s m ρ) (answer s m ρ t a b) ↔ ready s t := by
  have eq := congrArg Prod.snd
    (Security.Honest.Mask.first s.g s.h s.scope s.z t.2.2 (inputs m ρ) b)
  exact iff_of_eq (congrArg (fun z => z ≠ 0) eq)
end

end CredProofs.Security.Concrete.FamilyTape
