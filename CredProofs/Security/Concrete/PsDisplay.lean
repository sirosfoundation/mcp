import CredProofs.Security.Concrete.PsTape
import CredProofs.Security.Concrete.CoinProjection

/-! §VII. At a fixed signed PS row price only the previously occupied cells at this issuer and nonce, across all digests. -/
namespace CredProofs.Security.Concrete.PsDisplay
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.PsPort
variable (s : Config G H T N D)
open Concrete.Triad Concrete.ThreeNotice Concrete.ThreeMarked
open Concrete.PsReply

open Concrete.PublicServiceData Concrete.PriorCharge

abbrev Board (H N D G T : Type) := Cache (Key H) N D G (First T G)
def live (pk : Key H) (m : Vector6) (sig : G × G) (n : N) (t : Board H N D G T) :=
  draw Coins >>= fun v => real (PsPort.inputs s) pk n t (plan s pk m sig n v)
def sampler (pk : Key H) (_aux : Unit) (d : Fr) (nym : G) (n : N) (t : Board H N D G T) :=
  simulate (PsPort.inputs s) t (draw Coins) (PsTape.build s pk d nym n)

theorem prior (k : PSKeys) (m : Vector6) (sig : G × G) (n : N) (t : Board H N D G T)
    (ok : Owners.usable s.scope s.base s.z m)
    (auth : Relations.psCheck (pairing s) s.bp (key s k) m sig)
    (sign : sig.2 = exponent k m • sig.1)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ht : Oracle.consistent t) :
    distance (live s (key s k) m sig n t)
      (sampler s (key s k) () (m 0) (Pseudonym.nym s.z s.scope m) n t) ≤
        (size (PublicPrior.relevant (key s k) n t) : Cost)/scalarOrder := by
  refine PublicPrior.bound (PsPort.inputs s) (key s k) n t (draw Coins)
    (plan s (key s k) m sig n) _ ht
    (fun z => PsReply.valid s m sig n z k ok auth sign)
    (fun w => PsTape.law s _ m sig n w _ auth.1 sign cyc ok.2.1)
    _ (CoinProjection.finite (key s k) n t ht) ?_ CoinProjection.coin (m 1 • s.g) hh
    CoinProjection.uniform_coin (fun _ => rfl)
  intro z i
  have E : visible (PublicPrior.target (PsPort.inputs s) (plan s (key s k) m sig n) z i)
      = (key s k,n) :=
    shown (PsPort.inputs s) (play s (key s k) m sig n z 0) (PublicPrior.cover i)
  exact ite_eq_left E

theorem finite (pk : Key H) (m : Vector6) (sig : G × G) (n : N) (t : Board H N D G T)
    (ht : Oracle.consistent t) (v : Outcome (Key H) N D G (Body G) (First T G))
    (seen : possible (live s pk m sig n t) v) : Oracle.consistent v.2 := by
  rw [live,possible,mem_support_bind_iff] at seen
  obtain ⟨_,_,seen⟩ := seen
  exact ThreeNotice.finite _ _ _ _ _ ht _ seen

theorem growth (k : PSKeys) (m : Vector6) (sig : G × G) (n : N) (t : Board H N D G T)
    (ok : Owners.usable s.scope s.base s.z m)
    (auth : Relations.psCheck (pairing s) s.bp (key s k) m sig)
    (sign : sig.2 = exponent k m • sig.1)
    (ht : Oracle.consistent t) (v : Outcome (Key H) N D G (Body G) (First T G))
    (seen : possible (live s (key s k) m sig n t) v) : Footprint.adds t v.2 3 := by
  rw [live,possible,mem_support_bind_iff] at seen
  obtain ⟨z,_,seen⟩ := seen
  exact ThreeNotice.growth _ _ _ _ _ ht (PsReply.valid s m sig n z k ok auth sign) v seen
end

end CredProofs.Security.Concrete.PsDisplay
