import CredProofs.Security.Concrete.DisjointJoin
import CredProofs.Security.Concrete.Wiring
import CredProofs.Security.Concrete.Representation

/-! §VII.A. Retain the six-message authentication, and use every commitment in the original three-position statement. -/
namespace CredProofs.Security.Concrete.DisjointSlice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Schemes.Readers

def restrict (f : Frame K N D G) : Header K N D G :=
  ⟨f.context,f.nonce,f.digest,f.disclosed,f.commitments ∘ Fin.castSucc⟩

theorem coords (i : Fin 2) : disjoint.positions i.castSucc = overlap.positions i := by
  fin_cases i <;> rfl

def relation (s : Setup G) : (Fr × Fr) →ₗ[Fr] G :=
  (LinearMap.toSpanSingleton Fr G s.g).comp (LinearMap.fst Fr _ _) +
  (LinearMap.toSpanSingleton Fr G s.h).comp (LinearMap.snd Fr _ _)

/-- Both responses use the same pair of challenges at all three commitments.
    No extra challenge or fresh draw is supplied to the third position. -/
theorem coordinates (s : Setup G) (C : Fin 3 → G) (a b : Fr)
    (u v : Fin 3 → Fr × Fr) (ne : a ≠ b)
    (eq : ∀ i, relation s (u i) - a • C i = relation s (v i) - b • C i) :
    ∀ i, relation s (diff (a,u i) (b,v i)) = C i :=
  fun i => Representation.linear _ _ _ _ (eq i) ne

def signed (s : Setup G) (f : Frame K N D G) (p : Proof G) (q : Pairs s f p)
    (m : Vector6) (ρ : Opens) : Prop :=
  m 0 = f.disclosed ∧ commitsAt s m ρ = f.commitments ∧
  resolved s f.commitments p.nym m ρ (read p q.a q.b)

theorem signed_of (s : Setup G) (f : Frame K N D G) (p : Proof G) (q : Pairs s f p)
    (m : Vector6) (ρ : Opens) (disc : m 0 = f.disclosed)
    (ok : ∀ i, relation s (m (disjoint.positions i),ρ i) = f.commitments i) :
    signed s f p q m ρ :=
  ⟨disc,funext ok,attach s f p q m ρ (funext ok)⟩

end

end CredProofs.Security.Concrete.DisjointSlice
