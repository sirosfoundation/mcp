import CredProofs.Security.Concrete.BbsScoring
import CredProofs.Security.Concrete.ThreeMarked

/-! §VII.A–B. The registered nonzero BBS randomizers, commitment and response guards, and the two-read late stop. -/
namespace CredProofs.Security.Concrete.BbsReply
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked

abbrev Coins := Opening × (Frˣ × Frˣ) × Response × NativePair.Tape
abbrev Draft (H N D G : Type) := Packet H N D G (Body G)

variable (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (v : Coins)
def reply (x : Fr) : Response :=
  BBS.respond v.2.2.1 sig.2 v.2.1.1 v.2.1.2 (fun i => m i.succ) v.1 x

def play (u : Fin 3 → Fr) : Draft H N D G :=
  let (a,b,d) := Randomization.points (num s pk m) sig v.2.1.1 v.2.1.2
  ⟨makeFront s.hash pk n (m 0) (commits s.toSetup m v.1),
   ⟨a,b,d,u 0,reply m sig v (u 0)⟩,
   answer s.toSetup m v.1 v.2.2.2 (u 1) (u 2)⟩

def plan : Plan H N D G (Body G) where
  play := play s pk m sig n v
  before := ∀ j, commits s.toSetup m v.1 j ≠ 0
  afterTwo w _ := decode (F:=Fr) w ≠ 0 ∧ nonzero (reply m sig v (decode w)) ∧
    ready s.toSetup v.2.2.2

theorem aligned (w : Words) (ok : Owners.usable s.scope s.base s.z m) :
    address (BbsPort.inputs s) (play s pk m sig n v (decode ∘ w)) =
      address (BbsPort.inputs s) (play s pk m sig n v 0) := by
  let f := makeFront s.hash pk n (m 0) (commits s.toSetup m v.1)
  have hc := Security.Honest.BBSPoints.address s.g s.h s.P s.Q s.Y (s.domain pk)
    m pos sig v.2.1.1 v.2.1.2 v.1 v.2.2.1 (decode (w 0))
  rw [show (fun i => (pos i).succ) = overlap.positions from funext coords] at hc
  obtain ⟨hd,hp⟩ := (correct s.toSetup m v.1 v.2.2.2 (w 1) (w 2) ok).1 f rfl
  let q := Randomization.points (num s pk m) sig v.2.1.1 v.2.1.2
  funext i
  fin_cases i
  · exact congrArg (fun x => Query.credential f (q.1,q.2.1,q.2.2,x)) hc
  · exact congrArg Query.date hd
  · exact congrArg Query.pm hp

theorem valid (k : Frˣ) (ok : Owners.usable s.scope s.base s.z m)
    (nz : num s (k.val • s.bp) m ≠ 0)
    (auth : (k.val + sig.2) • sig.1 = num s (k.val • s.bp) m) :
    Valid (BbsPort.inputs s) (k.val • s.bp) n (plan s (k.val • s.bp) m sig n v) := by
  refine ⟨fun w => aligned s _ m sig n v w ok,?_⟩
  intro w pre guard
  obtain ⟨a,b,d,_,eq⟩ := Security.Honest.BBSPoints.verify (pairing s) s.bp k (num s _)
    m sig v.2.1.1 v.2.1.2 (bilinear_pair s) nz auth
  obtain ⟨c,z,pm⟩ := guard
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,c,a,b,d,pre,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,eq⟩,?_⟩
  exact (correct (K:=H) (N:=N) (D:=D) s.toSetup m v.1 v.2.2.2 (w 1) (w 2) ok).2 pm
end

end CredProofs.Security.Concrete.BbsReply
