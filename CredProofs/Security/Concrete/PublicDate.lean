import CredProofs.Security.Concrete.DateOnly
import CredProofs.Security.Concrete.PublicSlots

/-! App. D.C. Two roles, two checks and distinct addresses. No pseudonym or third answer is supplied to the reader. -/
namespace CredProofs.Security.Concrete.PublicDate
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.Wiring
open Model Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.DateOnly Concrete.PublicScore
variable {B F Sig X : Type} (s : Inputs K N D G B F Sig X)
abbrev Request (K N D G B : Type) := Header K N D G × B × Transcript G
abbrev Evidence (Sig X : Type) := Recovered Sig X × Output
local notation "P" => Request K N D G B
local notation "A" => Query K N D G F

def index : A → Fin 2
  | .credential .. => 0
  | .date .. | .pm .. => 1

def explains (k : K) (m : Vector6) (p : P) (r : Evidence Sig X) : Prop :=
  ∃ a ρ, r.1 = .inl (m,a,ρ) ∧ s.authentic k m a ∧ m 0 = p.1.disclosed ∧
    commits s.toSetup m ρ = p.1.commitments ∧ same (m 1,ρ 0) r.2

def port : Slots.Protocol (A) K Vector6 N (P) (Evidence Sig X) 2 where
  issued k r := ∃ sig, s.authentic k r sig
  session p := p.1.nonce
  key p := ![.credential p.1 (s.first p.1 p.2.1),.date (ask s.toSetup p.1 p.2.2)]
  mandatory k n p := context s k n p.1
  check _ p := ![s.verify p.1 p.2.1,valid s.toSetup p.1 p.2.2]
  explains := explains s
  extract p v := (s.recover p.1 p.2.1 (v 0).2.1,DateOnly.read p.2.2 (v 1).2.2)

def candidate (r : Evidence Sig X) : Report Sig X := r.1.map (fun v => (v.1,v.2.1)) id

def conflict (r : Evidence Sig X) : Prop :=
  ∃ m a ρ, r.1 = .inl (m,a,ρ) ∧ relation s.toSetup (m 1,ρ 0) r.2

def install (auth : PublicSlots.credential s) :
    ReplayKit.Ready (A) K Vector6 N (P) (Evidence Sig X) 2 where
  port := port s
  owner := owner
  index := index
  aligned _ i := by fin_cases i <;> exact ⟨rfl,rfl⟩
  issuer k log _ r := won s k log (candidate r)
  localTest _ _ _ r := conflict s r
  result := by
    intro k n p ok v pairs log
    obtain ⟨eq,u,w,acc,acc',ne⟩ := pairs 0
    obtain ⟨pos,first⟩ := Query.credential.inj eq
    change p.1 = (v 0).1 at pos
    change s.first p.1 p.2.1 = s.first (v 0).1 (v 0).2.1 at first
    change s.verify (v 0).1 (v 0).2.1 w at acc'
    rw [← pos] at first acc'
    have hc := auth p.1 p.2.1 (v 0).2.1 u w acc acc' first ne
    obtain ⟨ed,a,b,ac,ad,nd⟩ := pairs 1
    have hr := qualified s.toSetup p.1 (v 1).1 p.2.2 (v 1).2.2 a b (Query.date.inj ed) ac ad nd
    have pk : p.1.context = k := ok.1
    subst k
    dsimp only [port,explains,candidate,conflict]
    cases he : s.recover p.1 p.2.1 (v 0).2.1 with
    | inr e =>
      rw [he] at hc
      exact .inr (.inl hc)
    | inl z =>
      rcases z with ⟨m,sig,ρ⟩
      rw [he] at hc
      obtain ⟨yes,d,op⟩ := hc
      by_cases was : m ∈ log
      · rcases join s.toSetup (m 1,ρ 0) _ _ (congrFun op 0) hr with good|bad
        · exact .inl ⟨m,was,sig,ρ,rfl,yes,d,op,good⟩
        · exact .inr (.inr ⟨m,sig,ρ,rfl,bad⟩)
      · exact .inr (.inl ⟨yes,was⟩)
end

end CredProofs.Security.Concrete.PublicDate
