import CredProofs.Security.Concrete.SeparatePort
import CredProofs.Security.Concrete.DisjointSharp

/-! App. D.D. Four distinct tags, the actual three committed points, one complete holder and vector row and one joint residual. The original keyed check remains separate from public sibling scoring. -/
namespace CredProofs.Security.Concrete.SeparateKeyed
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair
open Model Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.DisjointFamily Concrete.DisjointJoin Concrete.DisjointSlice
open Concrete.DisjointSharp Schemes.Readers
variable (s : SharpFrame.Config G N D) (hash : SeparatePort.Hash G N G D)

structure Input (G N D : Type) where
  header : Frame G N D G
  body : SharpFrame.Body G
  holder : Fr × Fr
  validity : Fr × Response
  family : Proof G

inductive Query (G N D : Type) where
  | holder (f : Frame G N D G) (body : SharpFrame.Body G) (a : G)
  | validity (f : Frame G N D G) (body : SharpFrame.Body G) (a : G × G × Fr × (Fin 3 → G))
  | dateTag (a : DateKey G N D G)
  | pmTag (a : PMKey G N D G)

abbrev Return (G : Type) := Readout Fr G 6 3 × NativeRead.Part
abbrev Row (G : Type) := G × Vector6
local notation "P" => Input G N D
local notation "A" => Query G N D

def validAt (x : Fr) (a : G) (e h : Fr) (m : Vector6) :=
  a ≠ 0 ∧ x+e ≠ 0 ∧ (x+e) • a = Keyed.numerator s.B s.Y (h • s.H) m

def explains (k : G) (r : Row G) (p : P) (v : Return G) : Prop :=
  ∃ x : Fr, ∃ a e h m ρ, k = x • s.U ∧ v.1 = .inl (a,e,h,m,ρ) ∧ r = (h • s.H,m) ∧
    validAt s x a e h m ∧ m 0 = p.header.disclosed ∧
    commitsAt s.toSetup m ρ = p.header.commitments ∧ agrees s.toSetup p.family.nym m ρ v.2

def test (x : Fr) (log : List (Row G)) (p : P) (v : Return G) : Prop :=
  match v.1 with
  | .inl (a,e,h,m,ρ) =>
    (validAt s x a e h m ∧ (h • s.H,m) ∉ log) ∨
    clash s.toSetup p.header.commitments v.2 (openAt m ρ) ∨ Wiring.exceptional s.toSetup v.2
  | .inr (.inl y) => y • s.U = x • s.U
  | .inr (.inr (h,m)) => Keyed.numerator s.B s.Y (h • s.H) m = 0

def score (k : G) (log : List (Row G)) (p : P) (v : Return G) :=
  ∃ x : Fr, s.U ≠ 0 ∧ k = x • s.U ∧ test s x log p v

def port : Slots.Protocol (A) G (Row G) N (P) (Return G) 4 where
  issued := (SharpSlots.protocol s).issued
  session p := p.header.nonce
  key p := ![.holder p.header p.body (Keyed.holderFirst s.H p.body.blinded p.holder.1 p.holder.2),
    .validity p.header p.body (first s p.header p.body p.validity),
    .dateTag (date s.toSetup p.header p.family),.pmTag (pm s.toSetup p.header p.family)]
  mandatory k n p := SeparatePort.alignedInput p.header hash k n ∧ s.U ≠ s.H ∧
    ∃ x : Fr, Relations.sharpCheck s.U k p.body.a p.body.b x
  check _ p := ![fun w => p.body.blinded ≠ 0 ∧ p.holder.1 = decode w,
    fun w => p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ (∀ i, p.header.commitments i ≠ 0) ∧
      p.validity.1 = decode w,
    SeparatePort.dateCheck s.toSetup p.header p.family,
    SeparatePort.nymCheck s.toSetup p.header p.family]
  explains := explains s
  extract p v := (readCore p.body.a p.holder (v 0).holder p.validity (v 1).validity,
    NativeRead.read p.family (v 2).family (v 3).family)

def owner : A → N
  | .holder f .. | .validity f .. => f.nonce
  | .dateTag a | .pmTag a => a.2.2.1

def index : A → Fin 4
  | .holder .. => 0
  | .validity .. => 1
  | .dateTag .. => 2
  | .pmTag .. => 3

theorem resolve (x : Fr) (log : List (Row G)) (p : P)
    (q : Pairs s.toSetup p.header p.family) (r : Readout Fr G 6 3)
    (ok : resolvedAt s p.header x p.family q r) :
    let v := (r,NativeRead.read p.family q.a q.b)
    (∃ l ∈ log, explains s (x • s.U) l p v) ∨ test s x log p v := by
  intro v
  rcases r with ⟨a,e,h,m,ρ⟩|y|⟨h,m⟩
  · obtain ⟨ha,ne,key,d,op,wire⟩ := ok
    by_cases mem : (h • s.H,m) ∈ log
    · rcases wire with good|bad
      · exact .inl ⟨_,mem,x,a,e,h,m,ρ,rfl,rfl,rfl,⟨ha,ne,key⟩,d,op,good⟩
      · exact .inr (.inr bad)
    · exact .inr (.inl ⟨⟨ha,ne,key⟩,mem⟩)
  · exact .inr ok
  · exact .inr ok

def install : ReplayKit.Ready (A) G (Row G) N (P) (Return G) 4 where
  port := port s hash
  owner := owner
  index := index
  aligned _ i := by fin_cases i <;> exact ⟨rfl,rfl⟩
  issuer := score s
  localTest _ _ _ _ := False
  result := by
    intro k n p ok v pairs log
    obtain ⟨_,_,x,hu,_,pub,eq⟩ := ok
    obtain ⟨h,u,u',h₀,h₀',nu⟩ := pairs 0
    obtain ⟨j,w,w',h₁,h₁',nw⟩ := pairs 1
    change _ ∧ p.holder.1 = decode u at h₀
    change _ ∧ (v 0).holder.1 = decode u' at h₀'
    change p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ _ ∧ p.validity.1 = decode w at h₁
    change _ ∧ _ ∧ _ ∧ (v 1).validity.1 = decode w' at h₁'
    obtain ⟨ed,a,b,ac,ad,nd⟩ := pairs 2
    obtain ⟨ep,c,d,pc,pd,np⟩ := pairs 3
    let r : Pairs s.toSetup p.header p.family := ⟨(v 2).header,(v 3).header,
      (v 2).family,(v 3).family,a,b,c,d,ac,ad,pc,pd,Query.dateTag.inj ed,Query.pmTag.inj ep,nd,np⟩
    obtain ⟨_,t,hold⟩ := Query.holder.inj h
    obtain ⟨g,y,assoc⟩ := Query.validity.inj j
    change p.body = (v 0).body at t
    change p.header = (v 1).header at g
    change p.body = (v 1).body at y
    change Keyed.holderFirst s.H p.body.blinded p.holder.1 p.holder.2 =
      Keyed.holderFirst s.H (v 0).body.blinded (v 0).holder.1 (v 0).holder.2 at hold
    change first s p.header p.body p.validity =
      first s (v 1).header (v 1).body (v 1).validity at assoc
    rw [← t] at hold
    rw [← g,← y] at assoc
    have rr := recover s p.header p.family r p.body x p.holder (v 0).holder
      p.validity (v 1).validity h₁.1 h₁.2.1 eq (by rw [h₀.2,h₀'.2]; exact nu)
      (by rw [h₁.2.2.2,h₁'.2.2.2]; exact nw) hold assoc
    rcases resolve s x log p r _ rr with good|bad
    · subst k
      exact .inl good
    · exact .inr (.inl ⟨x,hu,pub,bad⟩)
end

end CredProofs.Security.Concrete.SeparateKeyed
