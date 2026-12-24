import CredProofs.Applied.SignedEntries
import CredProofs.Applied.SeparateEntries

/-! App. D.C–D. Three signed slots with disjoint predicates. Both ordered PM coefficients must be nonzero. The keyed row fixes the registered issuer. -/
namespace CredProofs.Applied.SignedSeparate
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
    (hash : SeparatePort.Hash (PsPort.Key H) N G D) (ok : (PsPort.Key H) → Vector6 → Bool) (u s : Nat)
    (b : Plan (SeparatePort.Query (PsPort.Key H) N D G (SeparatePublic.PsImage V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (SeparatePort.Query (PsPort.Key H) N D G (SeparatePublic.PsImage V G)) (PsPort.Key H) S T N
      (Packet (SeparatePort.Input (PsPort.Key H) N D G (SeparatePublic.PsBody G)) 3) q) :
    SignedEntries.publicBound (SeparatePort.install _ (SeparatePublic.psCheck cfg hash))
      (SignedPrefix.psIssuer cfg) (publicRule true ok) u s b d :=
  SignedEntries.publicCase _ _ _ _ _ _ d true rfl (psValid cfg base)

theorem bbs [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (hash : SeparatePort.Hash H N G D) (ok : H → Vector6 → Bool) (u s : Nat)
    (b : Plan (SeparatePort.Query H N D G (SeparatePublic.BbsImage G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (SeparatePort.Query H N D G (SeparatePublic.BbsImage G)) H S T N
      (Packet (SeparatePort.Input H N D G (SeparatePublic.BbsBody G)) 3) q) :
    SignedEntries.publicBound (SeparatePort.install _ (SeparatePublic.bbsCheck cfg hash))
      (SignedPrefix.bbsIssuer cfg) (publicRule true ok) u s b d :=
  SignedEntries.publicCase _ _ _ _ _ _ d true rfl (bbsValid cfg)
end

variable [DecidableEq G] (cfg : SharpFrame.Config G N D)
  (hash : SeparatePort.Hash G N G D) (key : Frˣ)
  (ok : G → G × Vector6 → Bool) (u s : Nat)
  (b : Plan (SeparateKeyed.Query G N D) G (G × Vector6) (G × Fr) S)
  (d : Slots.Client (SeparateKeyed.Query G N D) G S T N (SeparateKeyed.Input G N D) q)

theorem keyed :
    SignedEntries.keyedBound (SeparateKeyed.install cfg hash)
      (SignedPrefix.keyedIssuer cfg (pure key)) (policy true ok) u s b d :=
  SignedEntries.keyedCase _ _ _ _ _ _ d true rfl (keyedValid cfg _)

end

end CredProofs.Applied.SignedSeparate
