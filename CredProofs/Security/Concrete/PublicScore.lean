import CredProofs.Security.Concrete.Triad
import CredProofs.Security.Concrete.Wiring

/-! §VII.B. The public credential reader produces one authenticator or a core-specific alternative. Charge only the two actual native tests locally. -/
namespace CredProofs.Security.Concrete.PublicScore
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)

structure Evidence (Sig X : Type) where
  core : Recovered Sig X
  parts : Part

abbrev Report (Sig X : Type) := (Vector6 × Sig) ⊕ X

def output (e : Evidence Sig X) : Report Sig X :=
  e.core.map (fun v => (v.1,v.2.1)) id

def linked (f : Header K N D G) : Recovered Sig X → Prop
  | .inl (m,a,ρ) =>
    s.authentic f.context m a ∧ m 0 = f.disclosed ∧ commits s.toSetup m ρ = f.commitments
  | .inr x => s.exception f.context x

def rowOK (k : K) (m : Vector6) (p : Packet K N D G B) (e : Evidence Sig X) : Prop :=
  ∃ a ρ, e.core = .inl (m,a,ρ) ∧ s.authentic k m a ∧ m 0 = p.header.disclosed ∧
    commits s.toSetup m ρ = p.header.commitments ∧
    agrees s.toSetup p.family.nym m ρ e.parts

def won (k : K) (log : List Vector6) : Report Sig X → Prop
  | .inl (m,a) => s.authentic k m a ∧ m ∉ log
  | .inr x => s.exception k x

def localTest (_ : K) (_ : List Vector6) (p : Packet K N D G B) (e : Evidence Sig X) : Prop :=
  (∃ m a ρ, e.core = .inl (m,a,ρ) ∧ clash s.toSetup p.header.commitments e.parts (openAt m ρ)) ∨
    exceptional s.toSetup e.parts

theorem resolve (k : K) (log : List Vector6) (p : Packet K N D G B)
    (e : Evidence Sig X) (pk : p.header.context = k)
    (ok : linked s p.header e.core)
    (family : good s.toSetup p.header.commitments p.family.nym e.parts) :
    (∃ l ∈ log, rowOK s k l p e) ∨ won s k log (output e) ∨ localTest s k log p e := by
  subst k
  cases eq : e.core with
  | inl a =>
    rcases a with ⟨m,a,ρ⟩
    rw [eq] at ok
    obtain ⟨validKey,raw,op⟩ := ok
    by_cases issued : m ∈ log
    · rcases Wiring.check s.toSetup _ _ m ρ _ family op with agree|bad|bad
      · exact .inl ⟨m,issued,a,ρ,eq,validKey,raw,op,agree⟩
      · exact .inr (.inr (.inl ⟨m,a,ρ,eq,bad⟩))
      · exact .inr (.inr (.inr bad))
    · right; left
      rw [output,eq]
      exact ⟨validKey,issued⟩
  | inr x =>
    rw [eq] at ok
    right; left
    rw [output,eq]
    exact ok
end

end CredProofs.Security.Concrete.PublicScore
