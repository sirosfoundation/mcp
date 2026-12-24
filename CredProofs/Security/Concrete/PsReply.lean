import CredProofs.Security.Concrete.PsPort
import CredProofs.Security.Concrete.ThreeMarked

/-! §VII.A–B. PS checks the ordinary pseudonym mask before any cache step. The three verifier addresses are computed again at the actual digest. -/
namespace CredProofs.Security.Concrete.PsReply
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.PsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked

abbrev Core := Frˣ × Fr × Response
abbrev Coins := Opening × Core × NativePair.Tape
abbrev Draft (H N D G : Type) := Packet (Key H) N D G (Body G)

variable (pk : Key H) (m : Vector6) (sig : G × G) (n : N) (v : Coins)
def body (ρ : Opening) (t : Core) (x : Fr) : Body G :=
  ⟨PS.blind sig t.1 t.2.1, x, t.2.2 + x • (m,t.2.1,ρ)⟩

def play (u : Fin 3 → Fr) : Draft H N D G :=
  ⟨makeFront s.hash pk n (m 0) (commits s.toSetup m v.1),
   body m sig v.1 v.2.1 (u 0),answer s.toSetup m v.1 v.2.2 (u 1) (u 2)⟩

def plan : Plan (Key H) N D G (Body G) where
  play := play s pk m sig n v
  before := ready s.toSetup v.2.2
  afterTwo _ _ := True

theorem valid (k : PSKeys) (ok : Owners.usable s.scope s.base s.z m)
    (auth : Relations.psCheck (pairing s) s.bp (key s k) m sig)
    (sign : sig.2 = exponent k m • sig.1) :
    Valid (PsPort.inputs s) (key s k) n (plan s (key s k) m sig n v) := by
  let f := makeFront s.hash (key s k) n (m 0) (commits s.toSetup m v.1)
  have link (w : Words) := Security.Honest.Pairing.randomized (pairing s) s.bp (IssuerKeys.plain k)
    m s.g s.h overlap.positions sig v.2.1.1 v.2.1.2.1 v.1 v.2.1.2.2 (decode (w 0))
    (bilinear_pair s) auth sign
  have roles (w : Words) := correct (K:=Key H) (N:=N) (D:=D) s.toSetup m v.1 v.2.2
    (w 1) (w 2) ok
  constructor
  · intro w
    obtain ⟨hd,hp⟩ := (roles w).1 f rfl
    funext i
    fin_cases i
    · exact congrArg (fun x => Query.credential f (PS.blind sig v.2.1.1 v.2.1.2.1,x)) (link w).2
    · exact congrArg Query.date hd
    · exact congrArg Query.pm hp
  · intro w pre _
    exact ⟨⟨rfl,rfl,rfl⟩,⟨(link w).1,rfl⟩,(roles w).2 pre⟩

end

end CredProofs.Security.Concrete.PsReply
