import CredProofs.Security.Concrete.NativePair
import CredProofs.Security.Honest.KeyedRate
import CredProofs.Security.Concrete.Four

/-! §VII.C and App. D.E. Public reconstruction of four tagged addresses and the designated verification decision. -/
namespace CredProofs.Security.Concrete.SharpFrame
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]

structure Config (G N D : Type) extends Setup G where
  U : G
  H : G
  B : G
  Y : Fin 6 → G
  hash : G → N → Fr → (Fin 2 → G) → D

structure Body (G : Type) where
  a : G
  b : G
  d : G
  blinded : G

structure Packet (G N D : Type) where
  header : Header G N D G
  body : Body G
  holder : Fr × Fr
  validity : Fr × Keyed.Response Fr 2
  family : Proof G

inductive Query (G N D : Type)
  | holder (f : Header G N D G) (body : Body G) (first : G)
  | validity (f : Header G N D G) (body : Body G) (first : G × G × Fr × (Fin 2 → G))
  | date (q : DateKey G N D G)
  | pm (q : PMKey G N D G)

abbrev Cache (G N D : Type) := Table (Query G N D) Word
abbrev Words := Fin 4 → Word

def oracle (G N D : Type) : Oracle (Query G N D) Word :=
  ⟨Classical.typeDecidableEq _,word⟩

variable (s : Config G N D)

def address (p : Packet G N D) : Fin 4 → Query G N D :=
  let v := p.body
  let f := p.header
  ![.holder f v (Keyed.holderFirst s.H v.blinded p.holder.1 p.holder.2),
    .validity f v (Keyed.reconstruct s.B s.H s.g s.h s.Y overlap.positions
      v.a v.b v.d v.blinded f.disclosed f.commitments p.validity.1 p.validity.2),
    .date (dateKey s.toSetup f p.family),.pm (pmKey s.toSetup f p.family)]

def context (issuer : G) (n : N) (f : Header G N D G) : Prop :=
  f.context = issuer ∧ f.nonce = n ∧
  f.digest = s.hash issuer n f.disclosed f.commitments

def accepts (x : Fr) (n : N) (p : Packet G N D) (w : Words) : Prop :=
  let v := p.body
  let f := p.header
  context s (x • s.U) n f ∧
  Keyed.coreChecks decode s.U s.H f.context v.a v.b v.d v.blinded f.commitments
    x p.holder.1 p.validity.1 (w 0) (w 1) ∧
  valid s.toSetup f.commitments p.family (w 2) (w 3)

open scoped Classical in
def judge (x : Fr) (z : N × Packet G N D) (w : Words) : Bool :=
  decide (accepts s x z.1 z.2 w)

theorem judge_iff (x : Fr) (z : N × Packet G N D) (w : Words) :
    judge s x z w = true ↔ accepts s x z.1 z.2 w := by simp [judge]

def verify (x : Fr) (n : N) (p : Packet G N D) (t : Cache G N D) := do
  let (w,u) ← Four.read (oracle G N D) (address s p) t
  return (judge s x (n,p) w,u)

def checkable (x : Fr) (n : N) (p : Packet G N D) (t : Cache G N D) :=
  ∃ w, accepts s x n p w ∧ ∀ i, t (address s p i) = some (w i)

theorem again (x : Fr) (n : N) (p : Packet G N D) (t : Cache G N D)
    (ok : checkable s x n p t) : verify s x n p t = pure (true,t) := by
  obtain ⟨w,ok,hit⟩ := ok
  have yes := (judge_iff s x (n,p) w).mpr ok
  simp only [verify,Four.cached (oracle G N D) hit,pure_bind,yes]

end

end CredProofs.Security.Concrete.SharpFrame
