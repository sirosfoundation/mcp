import CredProofs.Security.Concrete.Owners
import CredProofs.Security.Honest.Predicates
import CredProofs.Schemes.Layouts

/-! §VII.A. One native DATE and polynomial predicate port on the overlapping order. Both coordinates are authenticated by the client. -/
namespace CredProofs.Security.Concrete.NativePair
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]

structure Setup (G : Type) where
  g : G
  h : G
  scope : G
  base : G
  z : Fr

abbrev Header (K N D G : Type) := Front K N D Fr G 2

structure Proof (G : Type) where
  date : Date.Transcript Fr G 15
  nym : G
  pm : Fr × Pseudonym.Open Fr

abbrev DateKey (K N D G : Type) :=
  K × D × N × Nat × Nat × G × (Fin 16 → G) × (Fin 16 → G) × (Fin 16 → G)
abbrev PMKey (K N D G : Type) :=
  K × D × N × (Fin 2 → G) × G × (Fin 2 → G) × G

abbrev Opening := Fin 2 → Fr
abbrev Tape := (Fin 15 → Fr) × Date.Responses Fr 15 × Pseudonym.Open Fr

variable (s : Setup G)

def dateKey (f : Header K N D G) (p : Proof G) : DateKey K N D G :=
  Date.payload f.context f.digest f.nonce 0 40176 (f.commitments overlap.date) s.g s.h p.date

def pmKey (f : Header K N D G) (p : Proof G) : PMKey K N D G :=
  Pseudonym.payload f.context f.digest f.nonce s.g s.h s.scope s.z
    (f.commitments ∘ overlap.coefficients) p.nym p.pm

def valid (C : Fin 2 → G) (p : Proof G) (w y : Word) : Prop :=
  Date.accepts 0 40176 (C overlap.date) s.g decode w p.date ∧
  Pseudonym.accepts decode y s.g s.h s.scope s.base s.z (C ∘ overlap.coefficients) p.nym p.pm

def inputs (m : Vector6) (ρ : Opening) : Pseudonym.Open Fr :=
  fun i => (m (overlap.positions (overlap.coefficients i)),ρ (overlap.coefficients i))

def answer (m : Vector6) (ρ : Opening) (t : Tape) (a b : Fr) : Proof G :=
  ⟨Date.make s.g s.h 0 40176 (m 1).val (ρ overlap.date) t.1 t.2.1 a,
    Pseudonym.nym s.z s.scope m, Pseudonym.respond t.2.2 (inputs m ρ) b⟩

def ready (t : Tape) : Prop := (Pseudonym.image s.g s.h s.scope s.z t.2.2).2 ≠ 0

def commits (m : Vector6) (ρ : Opening) := Relations.commitments s.g s.h overlap.positions m ρ

theorem commits_unfold (m : Vector6) (ρ : Opening) :
    commits s m ρ = Relations.commitments s.g s.h overlap.positions m ρ := rfl

theorem correct (m : Vector6) (ρ : Opening) (t : Tape) (w y : Word)
    (ok : Owners.usable s.scope s.base s.z m) :
    let a := answer s m ρ t
    (∀ f : Header K N D G, f.commitments = commits s m ρ →
      dateKey s f (a (decode w) (decode y)) = dateKey s f (a 0 0) ∧
      pmKey s f (a (decode w) (decode y)) = pmKey s f (a 0 0)) ∧
    (ready s t → valid s (commits s m ρ) (a (decode w) (decode y)) w y) := by
  obtain ⟨verify,eq⟩ := Security.Predicates.Interval.verify decode w 0 40176 (m 1).val
    s.g s.h (ρ overlap.date) t.1 t.2.1 (by decide) (by decide) (Nat.zero_le _)
    ok.2.1 (by decide) (by decide)
  rw [ZMod.natCast_zmod_val] at verify
  obtain ⟨same,good⟩ := Security.Honest.Mask.accepts s.g s.h s.scope s.base s.z t.2.2
    (inputs m ρ) y ok.2.2
  refine ⟨fun f hf => ⟨?_,?_⟩,fun nz => ⟨verify,good nz⟩⟩
  · exact congrArg (fun first => (f.context,f.digest,f.nonce,0,40176,
      f.commitments overlap.date,first) : _ → DateKey K N D G) eq
  · dsimp only [pmKey,Pseudonym.payload]
    rw [hf]
    exact congrArg (fun first => (f.context,f.digest,f.nonce,
      commits s m ρ ∘ overlap.coefficients, Pseudonym.nym s.z s.scope m,first)
      : _ → PMKey K N D G) same.symm

end

end CredProofs.Security.Concrete.NativePair
