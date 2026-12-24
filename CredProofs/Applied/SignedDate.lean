import CredProofs.Applied.SignedEntries
import CredProofs.Applied.DateEntries

/-! App. D.C. DATE without a pseudonym. The pre-nonce interactive client is fixed before sampling each registered key. -/
namespace CredProofs.Applied.SignedDate
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars Security.Concrete.IssuePrefix
open Security.Concrete.SignedPrefix
noncomputable section
open Security.Concrete.Registration Security.Concrete.AnswerPacket
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
section
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]

theorem ps (cfg : PsPort.Config G H V N D) (base : cfg.signBase ≠ 0)
    (ok : (PsPort.Key H) → Vector6 → Bool) (u s : Nat)
    (b : Plan (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (Packet (PublicDate.Request (PsPort.Key H) N D G (PsPort.Body G)) 2) q) :
    SignedEntries.publicBound (PublicDate.install _ (PsRead.credential cfg))
      (SignedPrefix.psIssuer cfg) (publicRule false ok) u s b d :=
  SignedEntries.publicCase _ _ _ _ _ _ d false rfl (psValid cfg base)

theorem bbs [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (ok : H → Vector6 → Bool) (u s : Nat)
    (b : Plan (Triad.Query H N D G (BbsPort.First G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (Packet (PublicDate.Request H N D G (BbsPort.Body G)) 2) q) :
    SignedEntries.publicBound (PublicDate.install _ (BbsRead.credential cfg))
      (SignedPrefix.bbsIssuer cfg) (publicRule false ok) u s b d :=
  SignedEntries.publicCase _ _ _ _ _ _ d false rfl (bbsValid cfg)
end

variable [DecidableEq G] (cfg : SharpFrame.Config G N D)
  (ok : G → G × Vector6 → Bool) (u s : Nat)
  (b : Plan (SharpFrame.Query G N D) G (G × Vector6) (G × Fr) S)
  (d : Slots.Client (SharpFrame.Query G N D) G S T N (KeyedDate.Input G N D) q)

theorem keyed :
    SignedEntries.keyedBound (KeyedDate.install cfg)
      (SignedPrefix.keyedIssuer cfg (draw Frˣ)) (policy false ok) u s b d :=
  SignedEntries.keyedCase _ _ _ _ _ _ d false rfl (keyedValid cfg _)

end

end CredProofs.Applied.SignedDate
