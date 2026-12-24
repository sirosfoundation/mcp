import CredProofs.Security.Concrete.SharpSample
import CredProofs.Security.Concrete.Lookup
import CredProofs.Schemes.FullReport

/-! App. E.C. The prepared public points, the three prefix roles and the separate pseudonym role. Read the actual challenge words from the two table restrictions. -/
namespace CredProofs.Security.Concrete.FullFrame
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)

abbrev Header3 (G N D : Type) := Header G N D G
abbrev Front3 (G N D : Type) := Header3 G N D × Body G
abbrev PM := Fr × Pseudonym.Open Fr
abbrev Key4 (G N D : Type) := PMKey G N D G
abbrev Last (G N D : Type) := Table (Key4 G N D) Word
abbrev Triple := Fin 3 → Word

structure Stem (G N D : Type) where
  front : Front3 G N D
  holder : Fr × Fr
  validity : Fr × Keyed.Response Fr 2
  date : Date.Transcript Fr G 15

def head3 (p : Packet G N D) : Stem G N D :=
  ⟨(p.header,p.body),p.holder,p.validity,p.family.date⟩

def join (y : G) (a : Stem G N D) (u : PM) : Packet G N D :=
  ⟨a.front.1,a.front.2,a.holder,a.validity,⟨a.date,y,u⟩⟩

def addr3 (a : Stem G N D) : Fin 3 → Query G N D :=
  fun i => address s (join 0 a (0,0)) i.castSucc

def addr4 (f : Header3 G N D) (y : G) (u : PM) : Key4 G N D :=
  Pseudonym.payload f.context f.digest f.nonce s.g s.h s.scope s.z
    (f.commitments ∘ overlap.coefficients) y u

def pmOracle (G N D : Type) : Oracle (Key4 G N D) Word :=
  ⟨Classical.typeDecidableEq _,word⟩

def snapshot (a : Stem G N D) (t : Cache G N D) : Triple :=
  fun i => (t (addr3 s a i)).getD 0

def extend (w : Triple) (z : Word) : Words := ![w 0,w 1,w 2,z]

def pack (y : G) (a : Stem G N D) (r : PM) (t : Cache G N D) (u : Last G N D) :=
  (join y a r,extend (snapshot s a t) ((u (addr4 s a.front.1 y r)).getD 0))

def check (x : Fr) (n : N) (p : Packet G N D × Words) :=
  judge s x (n,p.1) p.2

abbrev FirstPart (G N D : Type) := Front3 G N D × Option (Stem G N D) × Cache G N D
abbrev LastPart (G N D : Type) := Option PM × Last G N D
abbrev Journal (G N D : Type) :=
  FullReport.Record (Query G N D) (Key4 G N D) Word (Stem G N D) PM (Front3 G N D)

theorem agree (p : Packet G N D) :
    addr3 s (head3 p) = (fun i : Fin 3 => address s p i.castSucc) := by
  funext i; fin_cases i <;> rfl

theorem distinct (a : Stem G N D) : Function.Injective (addr3 s a) :=
  (SharpSample.distinct s (join 0 a (0,0))).comp (Fin.castSucc_injective 3)

theorem part3 (y : G) (a : Stem G N D) (u : PM) :
    addr3 s a = (fun i : Fin 3 => address s (join y a u) i.castSucc) :=
  agree s (join y a u)

theorem part4 (y : G) (a : Stem G N D) (u : PM) :
    address s (join y a u) 3 = Query.pm (addr4 s a.front.1 y u) := rfl
end

end CredProofs.Security.Concrete.FullFrame
