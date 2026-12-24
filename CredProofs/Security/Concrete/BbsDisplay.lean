import CredProofs.Security.Concrete.BbsTape
import CredProofs.Security.Concrete.CoinProjection

/-! §VII. A fixed honest BBS credential, an auxiliary linked pair and the prior table, including the public verification result. -/
namespace CredProofs.Security.Concrete.BbsDisplay
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked
open Concrete.BbsReply

open Concrete.PublicServiceData Concrete.PriorCharge

abbrev Board (H N D G : Type) := Cache H N D G (First G)
def live (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (t : Board H N D G) :=
  draw Coins >>= fun v => real (BbsPort.inputs s) pk n t (plan s pk m sig n v)
def sampler (pk : H) (pair : G × G) (d : Fr) (nym : G) (n : N) (t : Board H N D G) :=
  simulate (BbsPort.inputs s) t (draw Coins) (BbsTape.build s pk pair d nym n)

theorem prior (k : Frˣ) (m : Vector6) (sig : G × Fr) (n : N) (t : Board H N D G)
    (pair : G × G) (link : Visible.linked k.val pair)
    (ok : Owners.usable s.scope s.base s.z m)
    (nz : num s (k.val • s.bp) m ≠ 0) (auth : (k.val + sig.2) • sig.1 = num s (k.val • s.bp) m)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ht : Oracle.consistent t) :
    distance (live s (k.val • s.bp) m sig n t)
      (sampler s (k.val • s.bp) pair (m 0) (Pseudonym.nym s.z s.scope m) n t) ≤
        (size t : Cost)/scalarOrder := by
  exact PublicPrior.bound (BbsPort.inputs s) (k.val • s.bp) n t (draw Coins)
    (plan s (k.val • s.bp) m sig n) _ ht
    (fun z => BbsReply.valid s m sig n z k ok nz auth)
    (fun w => BbsTape.law s k pair m sig n w link nz auth cyc ok.2.1)
    t ht (fun _ _ => rfl) CoinProjection.coin (m 1 • s.g) hh
    CoinProjection.uniform_coin (fun _ => rfl)

theorem finite (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (t : Board H N D G)
    (ht : Oracle.consistent t) (v : Outcome H N D G (Body G) (First G))
    (seen : possible (live s pk m sig n t) v) : Oracle.consistent v.2 := by
  rw [live,possible,mem_support_bind_iff] at seen
  obtain ⟨_,_,seen⟩ := seen
  exact ThreeNotice.finite _ _ _ _ _ ht _ seen

theorem growth (k : Frˣ) (m : Vector6) (sig : G × Fr) (n : N) (t : Board H N D G)
    (ok : Owners.usable s.scope s.base s.z m)
    (nz : num s (k.val • s.bp) m ≠ 0) (auth : (k.val + sig.2) • sig.1 = num s (k.val • s.bp) m)
    (ht : Oracle.consistent t) (v : Outcome H N D G (Body G) (First G))
    (seen : possible (live s (k.val • s.bp) m sig n t) v) : Footprint.adds t v.2 3 := by
  rw [live,possible,mem_support_bind_iff] at seen
  obtain ⟨z,_,seen⟩ := seen
  exact ThreeNotice.growth _ _ _ _ _ ht (BbsReply.valid s m sig n z k ok nz auth) v seen
end

end CredProofs.Security.Concrete.BbsDisplay
