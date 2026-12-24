import CredProofs.Security.Concrete.NativePair

/-! §VII.A–B. Two public installations share the native family addresses. The credential address includes the complete recomputed header. All three raw replies are submitted. -/
namespace CredProofs.Security.Concrete.Triad
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
open Model
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]

structure Packet (K N D G B : Type) where
  header : Header K N D G
  body : B
  family : Proof G

abbrev Words := Fin 3 → Word
abbrev Submitted (K N D G B : Type) := Packet K N D G B × Words

inductive Query (K N D G F : Type) where
  | credential (f : Header K N D G) (v : F)
  | date (q : DateKey K N D G)
  | pm (q : PMKey K N D G)

abbrev Cache (K N D G F : Type) := Table (Query K N D G F) Word
def oracle (K N D G F : Type) : Oracle (Query K N D G F) Word :=
  ⟨Classical.typeDecidableEq _,word⟩

abbrev Recovered (Sig X : Type) := (Vector6 × Sig × Opening) ⊕ X

structure Inputs (K N D G B F Sig X : Type) extends Setup G where
  hash : K → N → Fr → (Fin 2 → G) → D
  first : Header K N D G → B → F
  verify : Header K N D G → B → Word → Prop
  authentic : K → Vector6 → Sig → Prop
  exception : K → X → Prop
  recover : Header K N D G → B → B → Recovered Sig X

variable (s : Inputs K N D G B F Sig X)

def address (p : Packet K N D G B) : Fin 3 → Query K N D G F :=
  ![.credential p.header (s.first p.header p.body),
    .date (dateKey s.toSetup p.header p.family),.pm (pmKey s.toSetup p.header p.family)]

def context (pk : K) (n : N) (f : Header K N D G) : Prop :=
  f.context = pk ∧ f.nonce = n ∧ f.digest = s.hash pk n f.disclosed f.commitments

def accepts (pk : K) (n : N) (p : Packet K N D G B) (w : Words) : Prop :=
  context s pk n p.header ∧ s.verify p.header p.body (w 0) ∧
  valid s.toSetup p.header.commitments p.family (w 1) (w 2)

open scoped Classical in
def decideAt (pk : K) (n : N) (p : Packet K N D G B) (w : Words) : Bool :=
  decide (accepts s pk n p w)

def owner : Query K N D G F → N
  | .credential f _ => f.nonce
  | .date t => t.2.2.1
  | .pm t => t.2.2.1

def index : Query K N D G F → Fin 3
  | .credential .. => 0
  | .date .. => 1
  | .pm .. => 2

theorem tags (p : Packet K N D G B) (i : Fin 3) :
    owner (address s p i) = p.header.nonce ∧ index (address s p i) = i := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem injective (p : Packet K N D G B) : Function.Injective (address s p) :=
  Function.LeftInverse.injective (g := index) (fun i => (tags s p i).2)

def visible (q : Query K N D G F) : K × N :=
  match q with
  | .credential f _ => (f.context,f.nonce)
  | .date t => (t.1,t.2.2.1)
  | .pm t => (t.1,t.2.2.1)

theorem shown (p : Packet K N D G B) (i : Fin 3) :
    visible (address s p i) = (p.header.context,p.header.nonce) := by
  fin_cases i <;> rfl
end

end CredProofs.Security.Concrete.Triad
