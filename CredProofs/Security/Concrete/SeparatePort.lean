import CredProofs.Security.Concrete.DisjointSlice
import CredProofs.Security.Concrete.ReplayKit

/-! App. D.C. Reconstruct the native evidence using the three-position digest and three distinct tagged checks. The core return contains all signed values and all three openings. -/
namespace CredProofs.Security.Concrete.SeparatePort
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair
open Model Schemes.Honest
noncomputable section
variable {G K N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Concrete.DisjointSlice

variable {B F Sig X : Type}
abbrev Hash (K N G D : Type) := K → N → Fr → (Fin 3 → G) → D

def dateCheck (s : Setup G) (f : Frame K N D G) (p : Proof G) (w : Word) : Prop :=
  Date.accepts 0 40176 (f.commitments disjoint.date) s.g decode w p.date

def nymCheck (s : Setup G) (f : Frame K N D G) (p : Proof G) (w : Word) : Prop :=
  Pseudonym.accepts decode w s.g s.h s.scope s.base s.z
    (f.commitments ∘ disjoint.coefficients) p.nym p.pm

def alignedInput (f : Frame K N D G) (hash : Hash K N G D) (k : K) (n : N) : Prop :=
  f.context = k ∧ f.nonce = n ∧ f.digest = hash k n f.disclosed f.commitments

abbrev Raw (Sig X : Type) := (Vector6 × Sig × Opens) ⊕ X

structure Method (K N D G B F Sig X : Type) extends Setup G where
  hash : Hash K N G D
  first : Frame K N D G → B → F
  verify : Frame K N D G → B → Word → Prop
  auth : K → Vector6 → Sig → Prop
  other : K → X → Prop
  recover : Frame K N D G → B → B → Raw Sig X

abbrev Input (K N D G B : Type) := Frame K N D G × B × Proof G
abbrev Return (Sig X : Type) := Raw Sig X × NativeRead.Part

inductive Query (K N D G F : Type) where
  | core (f : Frame K N D G) (a : F)
  | dateTag (a : DateKey K N D G)
  | pmTag (a : PMKey K N D G)

local notation "P" => Input K N D G B
local notation "A" => Query K N D G F
variable (s : Method K N D G B F Sig X)

def recovered (f : Frame K N D G) (p : Proof G) (h : Pairs s.toSetup f p) : Raw Sig X → Prop
  | .inl (m,a,ρ) => s.auth f.context m a ∧ signed s.toSetup f p h m ρ
  | .inr z => s.other f.context z

def sound : Prop :=
  ∀ (f : Frame K N D G) (p : Proof G) (h : Pairs s.toSetup f p)
    (a b : B) (u v : Word), s.verify f a u → s.verify f b v →
    s.first f a = s.first f b → Readers.compatible (decode (F:=Fr)) u v →
    recovered s f p h (s.recover f a b)

def issuerTest (k : K) (log : List Vector6) (_ : P) (r : Return Sig X) : Prop :=
  match r.1 with
  | .inl (m,a,_) => s.auth k m a ∧ m ∉ log
  | .inr z => s.other k z

def agreement (p : P) (m : Vector6) (ρ : Opens) (r : NativeRead.Part) :=
  agrees s.toSetup p.2.2.nym m ρ r

def explained (k : K) (m : Vector6) (p : P) (r : Return Sig X) : Prop :=
  ∃ a ρ, r.1 = .inl (m,a,ρ) ∧ s.auth k m a ∧ m 0 = p.1.disclosed ∧
    commitsAt s.toSetup m ρ = p.1.commitments ∧ agreement s p m ρ r.2

def conflict (_ : K) (_ : List Vector6) (p : P) (r : Return Sig X) : Prop :=
  (∃ m a ρ, r.1 = .inl (m,a,ρ) ∧
    clash s.toSetup p.1.commitments r.2 (openAt m ρ)) ∨ Wiring.exceptional s.toSetup r.2

def port : Slots.Protocol (A) K Vector6 N (P) (Return Sig X) 3 where
  issued k m := ∃ a, s.auth k m a
  session p := p.1.nonce
  key p := ![.core p.1 (s.first p.1 p.2.1),.dateTag (date s.toSetup p.1 p.2.2),
    .pmTag (pm s.toSetup p.1 p.2.2)]
  mandatory k n p := alignedInput p.1 s.hash k n
  check _ p := ![s.verify p.1 p.2.1,dateCheck s.toSetup p.1 p.2.2,nymCheck s.toSetup p.1 p.2.2]
  explains := explained s
  extract p v := (s.recover p.1 p.2.1 (v 0).2.1,NativeRead.read p.2.2 (v 1).2.2 (v 2).2.2)

def owner : A → N
  | .core f _ => f.nonce
  | .dateTag a | .pmTag a => a.2.2.1

def index : A → Fin 3
  | .core .. => 0
  | .dateTag .. => 1
  | .pmTag .. => 2

def install (auth : sound s) : ReplayKit.Ready (A) K Vector6 N (P) (Return Sig X) 3 where
  port := port s
  owner := owner
  index := index
  aligned _ i := by fin_cases i <;> exact ⟨rfl,rfl⟩
  issuer := issuerTest s
  localTest := conflict s
  result := by
    intro k n p ok v pairs log
    obtain ⟨eq,u,w,acc,acc',ne⟩ := pairs 0
    obtain ⟨pos,first⟩ := Query.core.inj eq
    change p.1 = (v 0).1 at pos
    change s.first p.1 p.2.1 = s.first (v 0).1 (v 0).2.1 at first
    change s.verify (v 0).1 (v 0).2.1 w at acc'
    rw [← pos] at first acc'
    obtain ⟨ed,a,b,ac,ad,nd⟩ := pairs 1
    obtain ⟨ep,c,d,pc,pd,np⟩ := pairs 2
    let h : Pairs s.toSetup p.1 p.2.2 := ⟨(v 1).1,(v 2).1,(v 1).2.2,(v 2).2.2,a,b,c,d,ac,ad,
      pc,pd,Query.dateTag.inj ed,Query.pmTag.inj ep,nd,np⟩
    have hc := auth p.1 p.2.2 h p.2.1 (v 0).2.1 u w acc acc' first ne
    have pk : p.1.context = k := ok.1
    subst k
    dsimp only [port,explained,conflict,issuerTest]
    cases he : s.recover p.1 p.2.1 (v 0).2.1 with
    | inr e =>
      rw [he] at hc
      exact .inr (.inl hc)
    | inl z =>
      rcases z with ⟨m,sig,ρ⟩
      rw [he] at hc
      obtain ⟨yes,dsc,op,good⟩ := hc
      by_cases was : m ∈ log
      · rcases good with good|bad|bad
        · exact .inl ⟨m,was,sig,ρ,rfl,yes,dsc,op,good⟩
        · exact .inr (.inr (.inl ⟨m,sig,ρ,rfl,bad⟩))
        · exact .inr (.inr (.inr bad))
      · exact .inr (.inl ⟨yes,was⟩)
end

end CredProofs.Security.Concrete.SeparatePort
